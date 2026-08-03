use super::{escape_identifier, escape_literal, ClickHouseClient};
use anyhow::{bail, Context, Result};
use fs2::FileExt;
use futures_util::{stream, TryStreamExt};
use serde::Deserialize;
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;
use std::fs::{self, File, OpenOptions};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};
use url::{Host, Url};

const BACKFILL_PAGE_SIZE: usize = 64;
const REFRESH_CONCURRENCY: usize = 4;
const MAX_UNSTABLE_REFRESH_ATTEMPTS: usize = 8;
const MAX_PROJECTED_TEXT_SUMMARY_CHARS: usize = 65_536;
const MAX_PROJECTED_PAYLOAD_SUMMARY_CHARS: usize = 131_071;
const BACKFILL_LOCK_WAIT: Duration = Duration::from_secs(60 * 60);
const SESSION_LOCK_WAIT: Duration = Duration::from_secs(15 * 60);
const LOCK_RETRY_INTERVAL: Duration = Duration::from_millis(100);

#[derive(Debug)]
struct ProjectionLock {
    file: File,
}

impl Drop for ProjectionLock {
    fn drop(&mut self) {
        let _ = FileExt::unlock(&self.file);
    }
}

fn lock_key(parts: &[&str]) -> String {
    let mut digest = Sha256::new();
    for part in parts {
        digest.update((part.len() as u64).to_le_bytes());
        digest.update(part.as_bytes());
    }
    digest
        .finalize()
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect()
}

fn canonical_backend_lock_key(raw_url: &str, database: &str) -> String {
    let endpoint = match Url::parse(raw_url) {
        Ok(url) => {
            let host = match url.host() {
                Some(Host::Domain(host)) => {
                    let host = host.trim_end_matches('.');
                    if host.eq_ignore_ascii_case("localhost") {
                        "local-endpoint".to_string()
                    } else {
                        format!("remote-domain:{host}")
                    }
                }
                Some(Host::Ipv4(host)) if host.is_loopback() || host.is_unspecified() => {
                    "local-endpoint".to_string()
                }
                Some(Host::Ipv6(host)) if host.is_loopback() || host.is_unspecified() => {
                    "local-endpoint".to_string()
                }
                Some(Host::Ipv4(host)) => format!("remote-ipv4:{host}"),
                Some(Host::Ipv6(host)) => format!("remote-ipv6:[{host}]"),
                None => "missing-host".to_string(),
            };
            let port = url.port_or_known_default().unwrap_or(0);
            let path = url.path().trim_end_matches('/');
            let path = if path.is_empty() { "/" } else { path };
            format!(
                "{}://{host}:{port}{path}?{}",
                url.scheme(),
                url.query().unwrap_or_default()
            )
        }
        Err(_) => format!("unparsed:{raw_url}"),
    };
    // ClickHouse database identifiers are case-sensitive, so retain the exact
    // configured value instead of applying hostname-style normalization.
    lock_key(&[&endpoint, database])
}

#[cfg(not(test))]
fn projection_lock_root() -> PathBuf {
    std::env::var_os("HOME")
        .map(PathBuf::from)
        .map(|home| home.join(".moraine/run/mcp-open-locks-v1"))
        .unwrap_or_else(|| std::env::temp_dir().join("moraine-mcp-open-locks-v1"))
}

#[cfg(test)]
fn projection_lock_root() -> PathBuf {
    std::env::temp_dir()
        .canonicalize()
        .expect("test temporary directory must be canonicalizable")
        .join(format!(
            "moraine-mcp-open-locks-v1-test-{}",
            std::process::id()
        ))
}

fn create_private_lock_dir(path: &Path) -> Result<()> {
    #[cfg(unix)]
    {
        use std::ffi::CString;
        use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
        use std::os::unix::ffi::OsStrExt;

        let root = CString::new("/").expect("filesystem root contains no NUL");
        let mut directory = unsafe {
            OwnedFd::from_raw_fd(libc::open(
                root.as_ptr(),
                libc::O_RDONLY | libc::O_DIRECTORY | libc::O_CLOEXEC,
            ))
        };
        if directory.as_raw_fd() < 0 {
            return Err(std::io::Error::last_os_error()).context("failed to open filesystem root");
        }

        for component in path.components() {
            use std::path::Component;
            let Component::Normal(name) = component else {
                continue;
            };
            let name = CString::new(name.as_bytes()).context("lock directory contains NUL")?;
            let parent_fd = directory.as_raw_fd();
            let created = unsafe { libc::mkdirat(parent_fd, name.as_ptr(), 0o700) } == 0;
            if !created {
                let error = std::io::Error::last_os_error();
                if error.kind() != std::io::ErrorKind::AlreadyExists {
                    return Err(error).with_context(|| {
                        format!(
                            "failed to create projection lock directory {}",
                            path.display()
                        )
                    });
                }
            }
            let child_fd = unsafe {
                libc::openat(
                    parent_fd,
                    name.as_ptr(),
                    libc::O_RDONLY | libc::O_DIRECTORY | libc::O_CLOEXEC | libc::O_NOFOLLOW,
                )
            };
            if child_fd < 0 {
                return Err(std::io::Error::last_os_error()).with_context(|| {
                    format!(
                        "projection lock directory component is not a safe directory: {}",
                        name.to_string_lossy()
                    )
                });
            }
            directory = unsafe { OwnedFd::from_raw_fd(child_fd) };
        }

        if unsafe { libc::fchmod(directory.as_raw_fd(), 0o700) } != 0 {
            return Err(std::io::Error::last_os_error()).with_context(|| {
                format!(
                    "failed to secure projection lock directory {}",
                    path.display()
                )
            });
        }
    }
    #[cfg(not(unix))]
    fs::create_dir_all(path)?;
    Ok(())
}

fn open_lock_file(path: &Path) -> Result<File> {
    let mut options = OpenOptions::new();
    options.read(true).write(true).create(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600).custom_flags(libc::O_NOFOLLOW);
    }
    let file = options
        .open(path)
        .with_context(|| format!("failed to open projection lock {}", path.display()))?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        file.set_permissions(fs::Permissions::from_mode(0o600))
            .with_context(|| format!("failed to secure projection lock {}", path.display()))?;
    }
    Ok(file)
}

fn acquire_projection_lock_at(path: &Path, wait: Duration) -> Result<ProjectionLock> {
    let parent = path
        .parent()
        .context("projection lock path has no parent directory")?;
    create_private_lock_dir(parent).with_context(|| {
        format!(
            "failed to create projection lock directory {}",
            parent.display()
        )
    })?;
    let file = open_lock_file(path)?;
    let deadline = Instant::now() + wait;
    loop {
        match file.try_lock_exclusive() {
            Ok(()) => return Ok(ProjectionLock { file }),
            Err(error) if error.kind() == std::io::ErrorKind::WouldBlock => {
                if Instant::now() >= deadline {
                    bail!(
                        "timed out after {:.1}s waiting for projection lock {}",
                        wait.as_secs_f64(),
                        path.display()
                    );
                }
                std::thread::sleep(LOCK_RETRY_INTERVAL.min(wait));
            }
            Err(error) => {
                return Err(error).with_context(|| {
                    format!("failed to acquire projection lock {}", path.display())
                });
            }
        }
    }
}

#[derive(Debug, Deserialize)]
struct SessionHeadRow {
    slot: u8,
    generation: u64,
    source_revision: u64,
    dirty_revision: u64,
}

#[derive(Debug, Deserialize)]
struct SourceRevisionRow {
    source_revision: u64,
}

#[derive(Debug, Deserialize)]
struct DirtyRevisionRow {
    dirty_revision: u64,
}

#[derive(Debug, Deserialize)]
struct SessionIdRow {
    session_id: String,
}

#[derive(Debug, Deserialize)]
struct ProjectionStateRow {
    ready: u8,
    #[serde(default)]
    backfill_cursor: String,
}

fn projection_session_ids<I, S>(session_ids: I) -> BTreeSet<String>
where
    I: IntoIterator<Item = S>,
    S: AsRef<str>,
{
    session_ids
        .into_iter()
        .map(|session_id| session_id.as_ref().to_string())
        .filter(|session_id| !session_id.is_empty())
        .collect()
}

impl ClickHouseClient {
    async fn acquire_projection_lock(
        &self,
        scope: &'static str,
        identity: String,
        wait: Duration,
    ) -> Result<ProjectionLock> {
        let backend = canonical_backend_lock_key(&self.cfg.url, &self.cfg.database);
        let path = projection_lock_root()
            .join(backend)
            .join(format!("{scope}-{}.lock", lock_key(&[&identity])));
        tokio::task::spawn_blocking(move || acquire_projection_lock_at(&path, wait))
            .await
            .context("projection lock task failed")?
    }

    /// Rebuild complete canonical snapshots for the affected sessions and
    /// publish each session head only after its inactive children are durable.
    pub async fn refresh_mcp_open_read_model<I, S>(&self, session_ids: I) -> Result<()>
    where
        I: IntoIterator<Item = S>,
        S: AsRef<str>,
    {
        let session_ids = projection_session_ids(session_ids);

        stream::iter(session_ids.into_iter().map(Ok::<_, anyhow::Error>))
            .try_for_each_concurrent(REFRESH_CONCURRENCY, |session_id| async move {
                self.refresh_mcp_open_session_locked(&session_id).await
            })
            .await
    }

    /// Resume the historical projection and reconcile sessions dirtied while
    /// the DDL/backfill was running. Safe to call after every migrate command.
    pub async fn backfill_mcp_open_read_model(&self) -> Result<()> {
        self.backfill_mcp_open_read_model_with_progress(|_| {})
            .await
    }

    /// Backfill the read model and report the cumulative number of refreshed
    /// sessions after each bounded page.
    pub async fn backfill_mcp_open_read_model_with_progress<F>(
        &self,
        mut on_progress: F,
    ) -> Result<()>
    where
        F: FnMut(usize),
    {
        let _backfill_lock = self
            .acquire_projection_lock("backfill", "global".to_string(), BACKFILL_LOCK_WAIT)
            .await
            .context("failed to serialize MCP open backfill")?;
        let mut refreshed_sessions = 0;
        let state = self.mcp_open_projection_state().await?;
        let historical_complete = state.as_ref().is_some_and(|state| state.ready == 1);
        let mut cursor = state.map_or_else(String::new, |state| state.backfill_cursor);

        if !historical_complete {
            loop {
                let query = format!(
                    "SELECT session_id\n\
                     FROM (\n\
                       SELECT DISTINCT session_id\n\
                       FROM {}.events FINAL\n\
                       WHERE session_id > {}\n\
                         AND notEmpty(session_id)\n\
                     )\n\
                     ORDER BY session_id ASC\n\
                     LIMIT {}\n\
                     FORMAT JSONEachRow",
                    escape_identifier(&self.cfg.database),
                    escape_literal(&cursor),
                    BACKFILL_PAGE_SIZE,
                );
                let rows: Vec<SessionIdRow> = self
                    .query_json_each_row(&query, Some(&self.cfg.database))
                    .await
                    .context("failed to page MCP open backfill sessions")?;
                if rows.is_empty() {
                    break;
                }
                self.refresh_mcp_open_read_model(rows.iter().map(|row| row.session_id.as_str()))
                    .await?;
                cursor = rows.last().expect("non-empty page").session_id.clone();
                self.set_mcp_open_projection_state(false, &cursor).await?;
                refreshed_sessions += rows.len();
                on_progress(refreshed_sessions);
            }
        }

        loop {
            let query = format!(
                "SELECT d.session_id AS session_id\n\
                 FROM (\n\
                   SELECT session_id, dirty_revision\n\
                   FROM {}.mcp_open_dirty_sessions FINAL\n\
                 ) AS d\n\
                 LEFT JOIN (\n\
                   SELECT session_id, dirty_revision\n\
                   FROM {}.mcp_open_sessions FINAL\n\
                 ) AS s ON s.session_id = d.session_id\n\
                 WHERE notEmpty(d.session_id)\n\
                   AND d.dirty_revision > ifNull(s.dirty_revision, 0)\n\
                 ORDER BY d.session_id ASC\n\
                 LIMIT {}\n\
                 FORMAT JSONEachRow",
                escape_identifier(&self.cfg.database),
                escape_identifier(&self.cfg.database),
                BACKFILL_PAGE_SIZE,
            );
            let rows: Vec<SessionIdRow> = self
                .query_json_each_row(&query, Some(&self.cfg.database))
                .await
                .context("failed to read dirty MCP open sessions")?;
            if rows.is_empty() {
                break;
            }
            self.refresh_mcp_open_read_model(rows.iter().map(|row| row.session_id.as_str()))
                .await?;
            refreshed_sessions += rows.len();
            on_progress(refreshed_sessions);
        }

        self.set_mcp_open_projection_state(true, "").await?;
        Ok(())
    }

    pub async fn mcp_open_read_model_ready(&self) -> Result<bool> {
        Ok(self
            .mcp_open_projection_state()
            .await?
            .is_some_and(|state| state.ready == 1))
    }

    async fn mcp_open_projection_state(&self) -> Result<Option<ProjectionStateRow>> {
        let query = format!(
            "SELECT ready, backfill_cursor\n\
             FROM {}.mcp_open_projection_state FINAL\n\
             WHERE state_key = 'global'\n\
             LIMIT 1\n\
             FORMAT JSONEachRow",
            escape_identifier(&self.cfg.database),
        );
        let rows: Vec<ProjectionStateRow> = self
            .query_json_each_row(&query, Some(&self.cfg.database))
            .await?;
        Ok(rows.into_iter().next())
    }

    async fn set_mcp_open_projection_state(&self, ready: bool, cursor: &str) -> Result<()> {
        let statement = format!(
            "INSERT INTO {}.mcp_open_projection_state\n\
             (state_key, ready, generation, backfill_cursor)\n\
             VALUES ('global', {}, generateSnowflakeID(), {})",
            escape_identifier(&self.cfg.database),
            u8::from(ready),
            escape_literal(cursor),
        );
        self.request_text(&statement, None, Some(&self.cfg.database), false, None)
            .await?;
        Ok(())
    }

    async fn refresh_mcp_open_session_locked(&self, session_id: &str) -> Result<()> {
        let _session_lock = self
            .acquire_projection_lock("session", session_id.to_string(), SESSION_LOCK_WAIT)
            .await
            .with_context(|| {
                format!("failed to serialize MCP open refresh for session {session_id:?}")
            })?;
        // Re-read source/head state while holding the lock. A process that
        // waited behind another refresher will therefore observe and reuse the
        // published generation instead of rebuilding it.
        self.refresh_mcp_open_session(session_id).await
    }

    async fn refresh_mcp_open_session(&self, session_id: &str) -> Result<()> {
        for _ in 0..MAX_UNSTABLE_REFRESH_ATTEMPTS {
            let source_revision = self.session_source_revision(session_id).await?;
            if source_revision == 0 {
                return Ok(());
            }
            let dirty_revision = self.session_dirty_revision(session_id).await?;
            let head = self.mcp_open_session_head(session_id).await?;
            if head.as_ref().is_some_and(|head| {
                head.source_revision == source_revision && head.dirty_revision == dirty_revision
            }) {
                return Ok(());
            }

            let slot = head
                .as_ref()
                .map_or(0, |head| 1_u8.saturating_sub(head.slot));
            let generation = self.next_projection_generation().await?;

            self.insert_projected_events(session_id, slot, generation, source_revision)
                .await?;
            self.insert_projected_turns(session_id, slot, generation, source_revision)
                .await?;

            if self.session_source_revision(session_id).await? != source_revision
                || self.session_dirty_revision(session_id).await? != dirty_revision
            {
                continue;
            }
            if self
                .insert_projected_session_head(
                    session_id,
                    slot,
                    generation,
                    source_revision,
                    dirty_revision,
                )
                .await?
            {
                return Ok(());
            }
        }

        bail!(
            "MCP open projection source kept changing for session after {} attempts",
            MAX_UNSTABLE_REFRESH_ATTEMPTS
        )
    }

    async fn mcp_open_session_head(&self, session_id: &str) -> Result<Option<SessionHeadRow>> {
        let query = format!(
            "SELECT slot, generation, source_revision, dirty_revision\n\
             FROM {}.mcp_open_sessions FINAL\n\
             WHERE session_id = {}\n\
             LIMIT 1\n\
             FORMAT JSONEachRow",
            escape_identifier(&self.cfg.database),
            escape_literal(session_id),
        );
        let rows: Vec<SessionHeadRow> = self
            .query_json_each_row(&query, Some(&self.cfg.database))
            .await?;
        Ok(rows.into_iter().next())
    }

    async fn next_projection_generation(&self) -> Result<u64> {
        let rows: Vec<SourceRevisionRow> = self
            .query_json_each_row(
                "SELECT toUInt64(generateSnowflakeID()) AS source_revision FORMAT JSONEachRow",
                Some(&self.cfg.database),
            )
            .await?;
        rows.first()
            .map(|row| row.source_revision)
            .context("ClickHouse did not allocate an MCP open projection generation")
    }

    async fn session_source_revision(&self, session_id: &str) -> Result<u64> {
        let query = format!(
            "SELECT\n\
               if(count() = 0, toUInt64(0), toUInt64(cityHash64(arraySort(groupArray(tuple(event_uid, event_version)))))) AS source_revision\n\
             FROM (\n\
               SELECT event_uid, event_version\n\
               FROM {}.events FINAL\n\
               WHERE session_id = {}\n\
               ORDER BY event_uid ASC\n\
             )\n\
             FORMAT JSONEachRow",
            escape_identifier(&self.cfg.database),
            escape_literal(session_id),
        );
        let rows: Vec<SourceRevisionRow> = self
            .query_json_each_row(&query, Some(&self.cfg.database))
            .await?;
        Ok(rows.first().map_or(0, |row| row.source_revision))
    }

    async fn session_dirty_revision(&self, session_id: &str) -> Result<u64> {
        let query = format!(
            "SELECT dirty_revision\n\
             FROM {}.mcp_open_dirty_sessions FINAL\n\
             WHERE session_id = {}\n\
             LIMIT 1\n\
             FORMAT JSONEachRow",
            escape_identifier(&self.cfg.database),
            escape_literal(session_id),
        );
        let rows: Vec<DirtyRevisionRow> = self
            .query_json_each_row(&query, Some(&self.cfg.database))
            .await?;
        Ok(rows.first().map_or(0, |row| row.dirty_revision))
    }

    async fn insert_projected_events(
        &self,
        session_id: &str,
        slot: u8,
        generation: u64,
        source_revision: u64,
    ) -> Result<()> {
        let database = escape_identifier(&self.cfg.database);
        let ctes = projection_ctes(&database, session_id, source_revision);
        let statement = format!(
            "INSERT INTO {database}.mcp_open_events\n\
             (event_uid, slot, generation, session_id, event_order, turn_seq,\n\
              event_time, actor_role, event_class, payload_type, event_type, event_ordinal,\n\
              call_id, name, phase, item_id, source_ref, text_content, payload_json,\n\
              token_usage_json, endpoint_kind, token_usage_buckets, token_usage_native_units,\n\
              previous_event_uid, next_event_uid)\n\
             {ctes}\n\
             SELECT\n\
               event_uid, {slot}, {generation}, session_id, event_order, turn_seq,\n\
               event_time, actor_role, event_class, payload_type, event_type, event_ordinal,\n\
               call_id, name, phase, item_id, source_ref, text_content, payload_json,\n\
               token_usage_json, endpoint_kind, token_usage_buckets, token_usage_native_units,\n\
               previous_event_uid, next_event_uid\n\
             FROM enriched",
        );
        self.request_text(&statement, None, Some(&self.cfg.database), false, None)
            .await?;
        Ok(())
    }

    async fn insert_projected_turns(
        &self,
        session_id: &str,
        slot: u8,
        generation: u64,
        source_revision: u64,
    ) -> Result<()> {
        let database = escape_identifier(&self.cfg.database);
        let ctes = projection_ctes(&database, session_id, source_revision);
        let message = "(event_class = 'message' OR (event_class = 'event_msg' AND payload_type IN ('user_message', 'agent_message', 'message', 'text')))";
        let user_message = format!("(lowerUTF8(actor_role) = 'user' AND {message})");
        let assistant_message = format!("(lowerUTF8(actor_role) = 'assistant' AND {message})");
        let final_response_message =
            format!("({assistant_message} AND lowerUTF8(phase) != 'commentary')");
        let statement = format!(
            "INSERT INTO {database}.mcp_open_turns\n\
             (session_id, slot, generation, turn_seq, turn_id, started_at, ended_at,\n\
              total_events, user_messages, assistant_messages, tool_calls, tool_results, reasoning_items,\n\
              user_input_summary_source, final_response_summary_source, user_input_summary_is_payload, final_response_summary_is_payload,\n\
              user_input_event_uid, user_input_event_order, user_input_event_time, user_input_event_type,\n\
              final_response_event_uid, final_response_event_order, final_response_event_time, final_response_event_type,\n\
              tools_called, normalized_event_types, completed, terminal_event_uid,\n\
              first_event_uid, first_event_order, first_event_time, first_event_type,\n\
              last_event_uid, last_event_order, last_event_time, last_event_type,\n\
              previous_turn_seq, previous_turn_id, previous_turn_started_at, previous_turn_ended_at,\n\
              next_turn_seq, next_turn_id, next_turn_started_at, next_turn_ended_at, event_summaries_json)\n\
             {ctes},\n\
             turn_rows AS (\n\
               SELECT\n\
                 session_id, turn_seq, anyIf(turn_id, turn_id != '') AS turn_id,\n\
                 min(event_time) AS started_at, max(event_time) AS ended_at, count() AS total_events,\n\
                 countIf(actor_role = 'user' AND event_class = 'message') AS user_messages,\n\
                 countIf(actor_role = 'assistant' AND event_class = 'message') AS assistant_messages,\n\
                 countIf(event_class = 'tool_call') AS tool_calls, countIf(event_class = 'tool_result') AS tool_results,\n\
                 countIf(event_class = 'reasoning') AS reasoning_items,\n\
                 argMinIf(summary_source, tuple(event_order, event_uid), {user_message}) AS user_input_summary_source,\n\
                 argMaxIf(summary_source, tuple(event_order, event_uid), {final_response_message}) AS final_response_summary_source,\n\
                 argMinIf(toUInt8(summary_is_payload), tuple(event_order, event_uid), {user_message}) AS user_input_summary_is_payload,\n\
                 argMaxIf(toUInt8(summary_is_payload), tuple(event_order, event_uid), {final_response_message}) AS final_response_summary_is_payload,\n\
                 argMinIf(event_uid, tuple(event_order, event_uid), {user_message}) AS user_input_event_uid,\n\
                 argMinIf(event_order, tuple(event_order, event_uid), {user_message}) AS user_input_event_order,\n\
                 argMinIf(event_time, tuple(event_order, event_uid), {user_message}) AS user_input_event_time,\n\
                 argMinIf(event_type, tuple(event_order, event_uid), {user_message}) AS user_input_event_type,\n\
                 argMaxIf(event_uid, tuple(event_order, event_uid), {final_response_message}) AS final_response_event_uid,\n\
                 argMaxIf(event_order, tuple(event_order, event_uid), {final_response_message}) AS final_response_event_order,\n\
                 argMaxIf(event_time, tuple(event_order, event_uid), {final_response_message}) AS final_response_event_time,\n\
                 argMaxIf(event_type, tuple(event_order, event_uid), {final_response_message}) AS final_response_event_type,\n\
                 arrayDistinct(arrayMap(x -> x.2, arraySort(groupArrayIf(tuple(event_order, tool_label), event_type = 'tool_call' AND tool_label != '')))) AS tools_called,\n\
                 arrayDistinct(arrayMap(x -> x.2, arraySort(groupArray(tuple(event_order, event_type))))) AS normalized_event_types,\n\
                 argMaxIf(toUInt8(payload_type = 'task_complete'), tuple(event_order, event_uid), payload_type IN ('task_complete', 'turn_aborted')) AS completed,\n\
                 argMaxIf(event_uid, tuple(event_order, event_uid), payload_type IN ('task_complete', 'turn_aborted')) AS terminal_event_uid,\n\
                 argMin(event_uid, tuple(event_order, event_uid)) AS first_event_uid,\n\
                 argMin(event_order, tuple(event_order, event_uid)) AS first_event_order,\n\
                 argMin(event_time, tuple(event_order, event_uid)) AS first_event_time,\n\
                 argMin(event_type, tuple(event_order, event_uid)) AS first_event_type,\n\
                 argMax(event_uid, tuple(event_order, event_uid)) AS last_event_uid,\n\
                 argMax(event_order, tuple(event_order, event_uid)) AS last_event_order,\n\
                 argMax(event_time, tuple(event_order, event_uid)) AS last_event_time,\n\
                 argMax(event_type, tuple(event_order, event_uid)) AS last_event_type,\n\
                 toJSONString(arrayMap(x -> x.2, arraySort(groupArray(tuple(event_order, event_summary))))) AS event_summaries_json\n\
               FROM summarized\n\
               GROUP BY session_id, turn_seq\n\
             ),\n\
             turn_neighbors AS (\n\
               SELECT *,\n\
                 lagInFrame(turn_seq, 1, toUInt32(0)) OVER turn_window AS previous_turn_seq,\n\
                 lagInFrame(turn_id, 1, '') OVER turn_window AS previous_turn_id,\n\
                 lagInFrame(started_at, 1, toDateTime64(0, 3)) OVER turn_window AS previous_turn_started_at,\n\
                 lagInFrame(ended_at, 1, toDateTime64(0, 3)) OVER turn_window AS previous_turn_ended_at,\n\
                 leadInFrame(turn_seq, 1, toUInt32(0)) OVER turn_window AS next_turn_seq,\n\
                 leadInFrame(turn_id, 1, '') OVER turn_window AS next_turn_id,\n\
                 leadInFrame(started_at, 1, toDateTime64(0, 3)) OVER turn_window AS next_turn_started_at,\n\
                 leadInFrame(ended_at, 1, toDateTime64(0, 3)) OVER turn_window AS next_turn_ended_at\n\
               FROM turn_rows\n\
               WINDOW turn_window AS (PARTITION BY session_id ORDER BY turn_seq ROWS BETWEEN UNBOUNDED PRECEDING AND UNBOUNDED FOLLOWING)\n\
             )\n\
             SELECT\n\
               session_id, {slot}, {generation}, turn_seq, turn_id, started_at, ended_at,\n\
               total_events, user_messages, assistant_messages, tool_calls, tool_results, reasoning_items,\n\
               user_input_summary_source, final_response_summary_source, user_input_summary_is_payload, final_response_summary_is_payload,\n\
               user_input_event_uid, user_input_event_order, user_input_event_time, user_input_event_type,\n\
               final_response_event_uid, final_response_event_order, final_response_event_time, final_response_event_type,\n\
               tools_called, normalized_event_types, completed, terminal_event_uid,\n\
               first_event_uid, first_event_order, first_event_time, first_event_type,\n\
               last_event_uid, last_event_order, last_event_time, last_event_type,\n\
               previous_turn_seq, previous_turn_id, previous_turn_started_at, previous_turn_ended_at,\n\
               next_turn_seq, next_turn_id, next_turn_started_at, next_turn_ended_at, event_summaries_json\n\
             FROM turn_neighbors",
        );
        self.request_text(&statement, None, Some(&self.cfg.database), false, None)
            .await?;
        Ok(())
    }

    async fn insert_projected_session_head(
        &self,
        session_id: &str,
        slot: u8,
        generation: u64,
        expected_source_revision: u64,
        dirty_revision: u64,
    ) -> Result<bool> {
        let database = escape_identifier(&self.cfg.database);
        let ctes = projection_ctes(&database, session_id, expected_source_revision);
        let statement = format!(
            "INSERT INTO {database}.mcp_open_sessions\n\
             (session_id, slot, generation, source_revision, dirty_revision, first_event_time,\n\
              last_event_time, total_turns, total_events, user_messages, assistant_messages,\n\
              tool_calls, tool_results, mode, first_event_uid, last_event_uid, last_actor_role,\n\
              title, source, harness, inference_provider, session_slug, session_summary,\n\
              completed, terminal_event_uid, origin_cwd)\n\
             {ctes},\n\
             header AS (\n\
               SELECT\n\
                 session_id, max(source_revision) AS source_revision, min(event_time) AS first_event_time,\n\
                 max(event_time) AS last_event_time, toUInt32(max(turn_seq)) AS total_turns, count() AS total_events,\n\
                 countIf(actor_role = 'user' AND event_class = 'message') AS user_messages,\n\
                 countIf(actor_role = 'assistant' AND event_class = 'message') AS assistant_messages,\n\
                 countIf(event_class = 'tool_call') AS tool_calls, countIf(event_class = 'tool_result') AS tool_results,\n\
                 multiIf(\n\
                   countIf(payload_type = 'web_search_call' OR payload_type = 'search_results_received' OR (payload_type = 'tool_use' AND name IN ('WebSearch', 'WebFetch'))) > 0, 'web_search',\n\
                   countIf(source_name = 'codex-mcp' OR lowerUTF8(name) IN ('search', 'open', 'list_sessions', 'file_attention')) > 0, 'mcp_internal',\n\
                   countIf(event_class IN ('tool_call', 'tool_result') OR payload_type = 'tool_use') > 0, 'tool_calling', 'chat') AS mode,\n\
                 argMin(event_uid, tuple(event_time, event_order, event_uid)) AS first_event_uid,\n\
                 argMax(event_uid, tuple(event_time, event_order, event_uid)) AS last_event_uid,\n\
                 argMax(actor_role, tuple(event_time, event_order, event_uid)) AS last_actor_role,\n\
                 ifNull(argMaxIf(nullIf(JSONExtractString(payload_json, 'title'), ''),\n\
                   tuple(event_ts, event_uid), event_class = 'session_meta'\n\
                     OR (source_name = 'omp' AND JSONExtractString(payload_json, 'type') IN ('title', 'title_change'))), '') AS latest_metadata_title,\n\
                 ifNull(argMaxIf(nullIf(JSONExtractString(payload_json, 'name'), ''),\n\
                   tuple(event_ts, event_uid), event_class = 'session_meta'), '') AS latest_metadata_name,\n\
                 ifNull(argMaxIf(nullIf(JSONExtractString(payload_json, 'summary'), ''),\n\
                   tuple(event_ts, event_uid), event_class = 'session_meta'), '') AS latest_metadata_summary,\n\
                 ifNull(argMinIf(nullIf(trimBoth(replaceRegexpOne(arrayElement(splitByChar('/', replaceAll(source_file, '\\\\', '/')), -1), '[.]jsonl$', '')), ''),\n\
                   tuple(event_ts, event_uid), source_name = 'omp' AND notEmpty(session_id)\n\
                     AND endsWith(source_file, '.jsonl')\n\
                     AND NOT endsWith(source_file, concat(session_id, '.jsonl'))), '') AS omp_dispatch_title,\n\
                 ifNull(argMax(nullIf(source_name, ''), tuple(event_ts, event_uid)), '') AS source,\n\
                 ifNull(argMax(nullIf(harness, ''), tuple(event_ts, event_uid)), '') AS harness,\n\
                 ifNull(argMax(nullIf(inference_provider, ''), tuple(event_ts, event_uid)), '') AS inference_provider,\n\
                 ifNull(argMaxIf(nullIf(JSONExtractString(payload_json, 'slug'), ''), tuple(event_ts, event_uid), event_class = 'session_meta'), '') AS session_slug,\n\
                 ifNull(argMinIf(cwd, tuple(event_ts, event_uid), cwd != ''), '') AS origin_cwd\n\
               FROM enriched\n\
               GROUP BY session_id\n\
               HAVING source_revision = {expected_source_revision}\n\
             ),\n\
             current_dirty AS (\n\
               SELECT if(count() = 0, toUInt64(0), toUInt64(max(dirty_revision))) AS dirty_revision\n\
               FROM {database}.mcp_open_dirty_sessions FINAL\n\
               WHERE session_id = {session_sql}\n\
             ),\n\
             terminal AS (\n\
               SELECT\n\
                 session_id, argMax(completed, turn_seq) AS completed, argMax(terminal_event_uid, turn_seq) AS terminal_event_uid\n\
               FROM {database}.mcp_open_turns FINAL\n\
               WHERE session_id = {session_sql} AND slot = {slot} AND generation = {generation} AND turn_seq > 0\n\
               GROUP BY session_id\n\
             )\n\
             SELECT\n\
               h.session_id, {slot}, {generation}, h.source_revision, {dirty_revision},\n\
               h.first_event_time, h.last_event_time, h.total_turns, h.total_events,\n\
               h.user_messages, h.assistant_messages, h.tool_calls, h.tool_results, h.mode,\n\
               h.first_event_uid, h.last_event_uid, h.last_actor_role,\n\
               if(h.source = 'omp', coalesce(nullIf(h.latest_metadata_title, ''), nullIf(h.latest_metadata_name, ''), nullIf(h.latest_metadata_summary, ''), nullIf(h.omp_dispatch_title, ''), ''), coalesce(nullIf(h.latest_metadata_title, ''), nullIf(h.latest_metadata_name, ''), '')), h.source,\n\
               h.harness, h.inference_provider, h.session_slug,\n\
               if(h.source = 'omp', coalesce(nullIf(h.latest_metadata_summary, ''), nullIf(h.latest_metadata_title, ''), nullIf(h.latest_metadata_name, ''), nullIf(h.omp_dispatch_title, ''), ''), coalesce(nullIf(h.latest_metadata_summary, ''), nullIf(h.latest_metadata_title, ''), nullIf(h.latest_metadata_name, ''), '')),\n\
               ifNull(t.completed, 0), ifNull(t.terminal_event_uid, ''), h.origin_cwd\n\
             FROM header AS h\n\
             CROSS JOIN current_dirty AS d\n\
             LEFT JOIN terminal AS t ON t.session_id = h.session_id\n\
             WHERE d.dirty_revision = {dirty_revision}",
            session_sql = escape_literal(session_id),
        );
        self.request_text(&statement, None, Some(&self.cfg.database), false, None)
            .await?;
        let head = self.mcp_open_session_head(session_id).await?;
        Ok(head.is_some_and(|head| {
            head.generation == generation
                && head.slot == slot
                && head.source_revision == expected_source_revision
                && head.dirty_revision == dirty_revision
        }))
    }
}

fn projection_ctes(database: &str, session_id: &str, source_revision: u64) -> String {
    let session_id = escape_literal(session_id);
    let event_type = event_type_sql();
    format!(
        "WITH\n\
         canonical AS (\n\
           SELECT\n\
             ingested_at, event_uid, session_id, source_name, harness, inference_provider, source_file,\n\
             source_generation, source_line_no, source_offset, source_ref, record_ts, event_ts,\n\
             event_kind AS event_class, actor_kind AS actor_role, payload_type, turn_index, toString(turn_index) AS turn_id, item_id,\n\
             tool_call_id AS call_id, tool_name AS name, if(tool_phase != '', tool_phase, op_status) AS phase,\n\
             text_content, payload_json, token_usage_json, endpoint_kind, token_usage_buckets,\n\
             token_usage_native_units, cwd, event_version\n\
           FROM {database}.events FINAL\n\
           WHERE session_id = {session_id}\n\
         ),\n\
         canonical_revision AS (\n\
           SELECT if(count() = 0, toUInt64(0), toUInt64(cityHash64(arraySort(groupArray(tuple(event_uid, event_version)))))) AS source_revision\n\
           FROM canonical\n\
         ),\n\
         ordered AS (\n\
           SELECT canonical.*,\n\
             ifNull(parseDateTime64BestEffortOrNull(record_ts), ingested_at) AS event_time,\n\
             row_number() OVER canonical_window AS event_order,\n\
             if(toUInt32(turn_index) > 0, toUInt32(turn_index), greatest(toUInt32(1), toUInt32(sum(if(actor_role = 'user' AND event_class = 'message', 1, 0)) OVER canonical_rows))) AS turn_seq,\n\
             revision.source_revision AS source_revision\n\
           FROM canonical\n\
           CROSS JOIN canonical_revision AS revision\n\
           WHERE revision.source_revision = {source_revision}\n\
           WINDOW\n\
             canonical_window AS (PARTITION BY session_id ORDER BY ifNull(parseDateTime64BestEffortOrNull(record_ts), ingested_at), source_file, source_generation, source_offset, source_line_no, event_uid),\n\
             canonical_rows AS (PARTITION BY session_id ORDER BY ifNull(parseDateTime64BestEffortOrNull(record_ts), ingested_at), source_file, source_generation, source_offset, source_line_no, event_uid ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW)\n\
         ),\n\
         typed AS (\n\
           SELECT *, {event_type} AS event_type,\n\
             empty(trimBoth(text_content)) AS summary_is_payload,\n\
             if(summary_is_payload,\n\
               leftUTF8(payload_json, {payload_summary_chars}),\n\
               leftUTF8(text_content, {text_summary_chars})) AS summary_source,\n\
             if(notEmpty(trimBoth(name)), trimBoth(name), trimBoth(call_id)) AS tool_label\n\
           FROM ordered\n\
         ),\n\
         enriched AS (\n\
           SELECT *,\n\
             toUInt32(row_number() OVER (PARTITION BY session_id, turn_seq ORDER BY event_order, event_uid)) AS event_ordinal,\n\
             lagInFrame(event_uid, 1, '') OVER event_window AS previous_event_uid,\n\
             leadInFrame(event_uid, 1, '') OVER event_window AS next_event_uid\n\
           FROM typed\n\
           WINDOW event_window AS (PARTITION BY session_id ORDER BY event_order, event_uid ROWS BETWEEN UNBOUNDED PRECEDING AND UNBOUNDED FOLLOWING)\n\
         ),\n\
         summarized AS (\n\
           SELECT *, CAST(tuple(\n\
             event_uid, event_order, toString(event_time),\n\
             toInt64(toUnixTimestamp64Milli(event_time)), actor_role, event_class, payload_type,\n\
             event_type, call_id, name, phase, summary_source, toUInt8(summary_is_payload)\n\
           ), 'Tuple(event_uid String, event_order UInt64, event_time String, event_unix_ms Int64, actor_role String, event_class String, payload_type String, event_type String, call_id String, name String, phase String, summary_source String, summary_is_payload UInt8)') AS event_summary\n\
           FROM enriched\n\
         )",
        payload_summary_chars = MAX_PROJECTED_PAYLOAD_SUMMARY_CHARS,
        text_summary_chars = MAX_PROJECTED_TEXT_SUMMARY_CHARS,
    )
}

fn event_type_sql() -> &'static str {
    "multiIf(\
      lowerUTF8(actor_role) = 'user' AND (event_class = 'message' OR (event_class = 'event_msg' AND payload_type IN ('user_message', 'agent_message', 'message', 'text', 'event_msg'))), 'user_input',\
      lowerUTF8(actor_role) = 'assistant' AND (event_class = 'message' OR (event_class = 'event_msg' AND payload_type IN ('user_message', 'agent_message', 'message', 'text', 'event_msg'))), 'assistant_response',\
      lowerUTF8(actor_role) != 'system' AND (event_class = 'reasoning' OR payload_type IN ('agent_reasoning', 'reasoning', 'thinking')), 'reasoning',\
      lowerUTF8(actor_role) != 'system' AND (event_class = 'tool_call' OR payload_type IN ('tool_use', 'function_call', 'custom_tool_call', 'web_search_call')), 'tool_call',\
      lowerUTF8(actor_role) != 'system' AND (event_class = 'tool_result' OR payload_type IN ('tool_result', 'function_call_output', 'custom_tool_call_output', 'search_results_received')), 'tool_response',\
      event_class IN ('compacted_raw', 'summary') OR payload_type IN ('compacted', 'summary'), 'compaction',\
      event_class = 'queue_operation' OR payload_type IN ('task_started', 'task_complete', 'turn_aborted', 'item_completed', 'queue-operation'), 'runtime',\
      lowerUTF8(actor_role) = 'system' OR event_class IN ('system', 'progress', 'file_history_snapshot') OR payload_type IN ('system', 'progress', 'file-history-snapshot', 'file_history_snapshot'), 'system',\
      'unknown')"
}

#[cfg(test)]
mod tests {
    use super::{
        acquire_projection_lock_at, canonical_backend_lock_key, lock_key, projection_lock_root,
        projection_session_ids,
    };
    use crate::ClickHouseClient;
    use axum::{extract::Query, extract::State, http::StatusCode, routing::post, Router};
    use moraine_config::ClickHouseConfig;
    use std::collections::BTreeSet;
    use std::collections::HashMap;
    use std::fs;
    use std::path::PathBuf;
    use std::process::Command;
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    use std::sync::{Arc, Mutex};
    use std::thread;
    use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

    const CHILD_LOCK_PATH: &str = "MORAINE_TEST_PROJECTION_LOCK_PATH";
    const CHILD_READY_PATH: &str = "MORAINE_TEST_PROJECTION_LOCK_READY";

    fn unique_test_dir(label: &str) -> PathBuf {
        let nonce = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("clock after epoch")
            .as_nanos();
        std::env::temp_dir()
            .canonicalize()
            .expect("test temporary directory must be canonicalizable")
            .join(format!("moraine-{label}-{}-{nonce}", std::process::id()))
    }

    #[test]
    fn projection_session_ids_drop_only_the_empty_storage_sentinel() {
        let ids = projection_session_ids(["", " ", "\u{a0}", "session"]);

        assert_eq!(
            ids,
            BTreeSet::from([" ".to_string(), "\u{a0}".to_string(), "session".to_string(),])
        );
    }

    #[test]
    fn projection_lock_keys_are_stable_and_boundary_safe() {
        assert_eq!(lock_key(&["ab", "c"]), lock_key(&["ab", "c"]));
        assert_ne!(lock_key(&["ab", "c"]), lock_key(&["a", "bc"]));
        assert_ne!(lock_key(&["backend-a"]), lock_key(&["backend-b"]));
    }

    #[test]
    fn backend_lock_key_collapses_only_known_equivalent_endpoints() {
        let local = canonical_backend_lock_key("http://localhost:8123", "moraine");
        assert_eq!(
            local,
            canonical_backend_lock_key("http://127.0.0.1:8123/", "moraine")
        );
        assert_eq!(
            local,
            canonical_backend_lock_key("http://[::1]:8123///", "moraine")
        );
        assert_eq!(
            local,
            canonical_backend_lock_key("http://0.0.0.0:8123", "moraine")
        );
        assert_eq!(
            local,
            canonical_backend_lock_key("http://[::]:8123/", "moraine")
        );
        assert_eq!(
            local,
            canonical_backend_lock_key("http://localhost.:8123", "moraine")
        );
        assert_eq!(
            canonical_backend_lock_key("http://example.com", "moraine"),
            canonical_backend_lock_key("http://EXAMPLE.com:80/", "moraine")
        );
        assert_eq!(
            canonical_backend_lock_key("http://example.com.:8123", "moraine"),
            canonical_backend_lock_key("http://example.com:8123", "moraine")
        );
        assert_ne!(
            local,
            canonical_backend_lock_key("http://10.0.0.1:8123", "moraine")
        );
        assert_ne!(
            canonical_backend_lock_key("http://one.example:8123", "moraine"),
            canonical_backend_lock_key("http://two.example:8123", "moraine")
        );
        assert_ne!(
            local,
            canonical_backend_lock_key("http://localhost:8123", "Moraine")
        );
    }

    #[cfg(unix)]
    #[test]
    fn projection_lock_files_are_private() {
        use std::os::unix::fs::PermissionsExt;

        let root = unique_test_dir("projection-lock-mode");
        let lock_path = root.join("nested").join("session.lock");
        let lock = acquire_projection_lock_at(&lock_path, Duration::from_secs(1))
            .expect("create private projection lock");
        let directory_mode = fs::metadata(lock_path.parent().expect("lock parent"))
            .expect("projection lock directory metadata")
            .permissions()
            .mode()
            & 0o777;
        let file_mode = fs::metadata(&lock_path)
            .expect("projection lock file metadata")
            .permissions()
            .mode()
            & 0o777;
        assert_eq!(directory_mode, 0o700);
        assert_eq!(file_mode, 0o600);
        drop(lock);
        fs::remove_dir_all(root).expect("remove projection lock mode test directory");
    }

    #[cfg(unix)]
    #[test]
    fn projection_lock_rejects_symlink_targets() {
        use std::os::unix::fs::symlink;

        let root = unique_test_dir("projection-lock-symlink");
        fs::create_dir_all(&root).expect("create projection lock symlink test directory");
        let target = root.join("target");
        fs::write(&target, b"do-not-touch").expect("write symlink target");
        let lock_path = root.join("session.lock");
        symlink(&target, &lock_path).expect("create projection lock symlink");

        let error = acquire_projection_lock_at(&lock_path, Duration::from_secs(1))
            .expect_err("projection lock must not follow a symlink");
        assert!(error.to_string().contains("failed to open projection lock"));
        assert_eq!(
            fs::read(&target).expect("read symlink target"),
            b"do-not-touch"
        );
        fs::remove_dir_all(root).expect("remove projection lock symlink test directory");
    }

    #[cfg(unix)]
    #[test]
    fn projection_lock_rejects_symlinked_parent_directories() {
        use std::os::unix::fs::symlink;

        let root = unique_test_dir("projection-lock-parent-symlink");
        let redirected = root.join("redirected");
        fs::create_dir_all(&redirected).expect("create redirection target");
        let linked_parent = root.join("linked-parent");
        symlink(&redirected, &linked_parent).expect("create parent directory symlink");
        let lock_path = linked_parent.join("nested").join("session.lock");

        let error = acquire_projection_lock_at(&lock_path, Duration::from_secs(1))
            .expect_err("projection lock must not follow a parent directory symlink");
        assert!(
            error
                .to_string()
                .contains("failed to create projection lock directory"),
            "unexpected error: {error:#}"
        );
        assert!(
            !redirected.join("nested").exists(),
            "lock acquisition must not create files through a symlinked parent"
        );
        fs::remove_dir_all(root).expect("remove parent symlink test directory");
    }

    #[test]
    fn projection_lock_child_helper() {
        let Ok(lock_path) = std::env::var(CHILD_LOCK_PATH) else {
            return;
        };
        let ready_path = PathBuf::from(
            std::env::var(CHILD_READY_PATH).expect("child ready path must accompany lock path"),
        );
        let _lock =
            acquire_projection_lock_at(PathBuf::from(lock_path).as_path(), Duration::from_secs(2))
                .expect("child acquires projection lock");
        fs::write(&ready_path, b"ready").expect("child records lock acquisition");
        thread::sleep(Duration::from_secs(30));
    }

    #[test]
    fn projection_lock_serializes_processes_and_recovers_after_crash() {
        let root = unique_test_dir("projection-lock");
        let lock_path = root.join("session.lock");
        let ready_path = root.join("ready");
        let mut child = Command::new(std::env::current_exe().expect("current test executable"))
            .arg("--exact")
            .arg("mcp_open_projection::tests::projection_lock_child_helper")
            .arg("--nocapture")
            .env(CHILD_LOCK_PATH, &lock_path)
            .env(CHILD_READY_PATH, &ready_path)
            .spawn()
            .expect("spawn projection lock child");

        let ready_deadline = Instant::now() + Duration::from_secs(5);
        while !ready_path.exists() && Instant::now() < ready_deadline {
            thread::sleep(Duration::from_millis(10));
        }
        assert!(ready_path.exists(), "child did not acquire lock in time");

        let blocked = acquire_projection_lock_at(&lock_path, Duration::from_millis(50));
        assert!(blocked
            .expect_err("second process must not enter the same projection critical section")
            .to_string()
            .contains("timed out"),);

        child
            .kill()
            .expect("terminate lock holder to simulate crash");
        child.wait().expect("reap lock holder");
        let recovered = acquire_projection_lock_at(&lock_path, Duration::from_secs(2))
            .expect("OS releases projection lock after holder crash");
        drop(recovered);
        fs::remove_dir_all(root).expect("remove projection lock test directory");
    }

    #[derive(Clone, Default)]
    struct ProjectionMockState {
        published: Arc<AtomicBool>,
        event_inserts: Arc<AtomicUsize>,
        active_state_reads: Arc<AtomicUsize>,
        max_active_state_reads: Arc<AtomicUsize>,
        queries: Arc<Mutex<Vec<String>>>,
    }

    async fn spawn_projection_mock(state: ProjectionMockState) -> String {
        async fn handler(
            State(state): State<ProjectionMockState>,
            Query(params): Query<HashMap<String, String>>,
        ) -> (StatusCode, String) {
            let query = params.get("query").cloned().unwrap_or_default();
            state
                .queries
                .lock()
                .expect("projection query log")
                .push(query.clone());
            if query.starts_with("INSERT INTO `moraine`.mcp_open_events") {
                state.event_inserts.fetch_add(1, Ordering::SeqCst);
                thread::sleep(Duration::from_millis(75));
                return (StatusCode::OK, String::new());
            }
            if query.starts_with("INSERT INTO `moraine`.mcp_open_sessions") {
                state.published.store(true, Ordering::SeqCst);
                return (StatusCode::OK, String::new());
            }
            if query.starts_with("INSERT INTO `moraine`.mcp_open_turns") {
                return (StatusCode::OK, String::new());
            }
            if query.starts_with("INSERT INTO `moraine`.mcp_open_projection_state") {
                return (StatusCode::OK, String::new());
            }
            if query.starts_with("SELECT ready, backfill_cursor") {
                let active = state.active_state_reads.fetch_add(1, Ordering::SeqCst) + 1;
                state
                    .max_active_state_reads
                    .fetch_max(active, Ordering::SeqCst);
                thread::sleep(Duration::from_millis(75));
                state.active_state_reads.fetch_sub(1, Ordering::SeqCst);
                return (
                    StatusCode::OK,
                    "{\"ready\":1,\"backfill_cursor\":\"\"}\n".to_string(),
                );
            }
            if query.starts_with("SELECT d.session_id AS session_id") {
                return (StatusCode::OK, String::new());
            }
            if query.contains("cityHash64(arraySort(groupArray") {
                return (StatusCode::OK, "{\"source_revision\":1}\n".to_string());
            }
            if query.starts_with("SELECT dirty_revision") {
                return (StatusCode::OK, "{\"dirty_revision\":1}\n".to_string());
            }
            if query.starts_with("SELECT slot, generation, source_revision, dirty_revision") {
                return if state.published.load(Ordering::SeqCst) {
                    (
                        StatusCode::OK,
                        "{\"slot\":0,\"generation\":42,\"source_revision\":1,\"dirty_revision\":1}\n"
                            .to_string(),
                    )
                } else {
                    (StatusCode::OK, String::new())
                };
            }
            if query.contains("generateSnowflakeID()) AS source_revision") {
                return (StatusCode::OK, "{\"source_revision\":42}\n".to_string());
            }
            (
                StatusCode::INTERNAL_SERVER_ERROR,
                format!("unexpected projection query: {query}"),
            )
        }

        let app = Router::new().route("/", post(handler)).with_state(state);
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0")
            .await
            .expect("bind projection mock");
        let address = listener.local_addr().expect("projection mock address");
        tokio::spawn(async move {
            let _ = axum::serve(listener, app).await;
        });
        format!("http://{address}")
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 4)]
    async fn concurrent_clients_singleflight_one_session_projection() {
        let state = ProjectionMockState::default();
        let url = spawn_projection_mock(state.clone()).await;
        let alias_url = url.replacen("127.0.0.1", "localhost", 1) + "/";
        let first_config = ClickHouseConfig {
            url: url.clone(),
            timeout_seconds: 5.0,
            ..ClickHouseConfig::default()
        };
        let second_config = ClickHouseConfig {
            url: alias_url,
            ..first_config.clone()
        };
        let first = ClickHouseClient::new(first_config).expect("first projection client");
        let second = ClickHouseClient::new(second_config).expect("second projection client");

        let (first_result, second_result) = tokio::join!(
            first.refresh_mcp_open_read_model(["shared-session"]),
            second.refresh_mcp_open_read_model(["shared-session"]),
        );
        assert!(
            first_result.is_ok() && second_result.is_ok(),
            "projection results: {first_result:?}, {second_result:?}; queries: {:#?}",
            state.queries.lock().expect("projection query log")
        );
        assert_eq!(state.event_inserts.load(Ordering::SeqCst), 1);

        let backend = canonical_backend_lock_key(&url, "moraine");
        let _ = fs::remove_dir_all(projection_lock_root().join(backend));
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 4)]
    async fn concurrent_backfills_are_host_serialized() {
        let state = ProjectionMockState::default();
        let url = spawn_projection_mock(state.clone()).await;
        let alias_url = url.replacen("127.0.0.1", "localhost", 1) + "/";
        let first_config = ClickHouseConfig {
            url: url.clone(),
            timeout_seconds: 5.0,
            ..ClickHouseConfig::default()
        };
        let second_config = ClickHouseConfig {
            url: alias_url,
            ..first_config.clone()
        };
        let first = ClickHouseClient::new(first_config).expect("first backfill client");
        let second = ClickHouseClient::new(second_config).expect("second backfill client");

        let (first_result, second_result) = tokio::join!(
            first.backfill_mcp_open_read_model(),
            second.backfill_mcp_open_read_model(),
        );
        first_result.expect("first backfill");
        second_result.expect("second backfill");
        assert_eq!(state.max_active_state_reads.load(Ordering::SeqCst), 1);

        let backend = canonical_backend_lock_key(&url, "moraine");
        let _ = fs::remove_dir_all(projection_lock_root().join(backend));
    }
}
