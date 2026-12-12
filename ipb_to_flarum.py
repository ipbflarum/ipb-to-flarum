#!/usr/bin/env python3
"""
ipb_to_flarum.py: migrate an IP.Board / Invision Community 4.x/5.x forum into Flarum 2.0.

It reads IP.Board's MySQL database and uploads/ folder and writes Flarum's database and public/
folder directly, so Flarum doesn't need to be running. It is a Python re-implementation of the
PHP importer at https://github.com/ernestdefoe/importer, with the Invision support of its
jpgnz/flarum-importer fork, which runs only inside a live Flarum installation.

    pip install pymysql beautifulsoup4 lxml bcrypt Pillow
    python3 ipb_to_flarum.py --help

README.md, next to this script, covers what you need first, a quick start, what is and isn't
migrated, and the known limitations. MIT licensed.
"""

from __future__ import annotations

import argparse
import base64
import functools
import ipaddress
import hashlib
import json
import mimetypes
import os
import re
import shlex
import shutil
import sqlite3
import sys
import time
import unicodedata
import uuid
from dataclasses import dataclass
from datetime import datetime, timezone
from decimal import ROUND_HALF_EVEN, Decimal

UTC = timezone.utc
from html import escape as html_escape
from html import unescape as html_unescape
from urllib.parse import quote as urllib_quote
from urllib.parse import unquote as urllib_unquote
from typing import Any, Callable, Iterable, Optional

try:
    import pymysql
    import pymysql.cursors
except ImportError:  # pragma: no cover
    sys.exit("Missing dependency: pip install pymysql")

try:
    from bs4 import BeautifulSoup, NavigableString, Tag
    from bs4.element import PreformattedString
except ImportError:  # pragma: no cover
    sys.exit("Missing dependency: pip install beautifulsoup4 lxml")

BS4_PARSER = "lxml"
try:
    import lxml  # noqa: F401
except ImportError:
    BS4_PARSER = "html.parser"


# ───────────────────────────── logging / small utils ──────────────────────

def _stamp() -> str:
    return datetime.now().strftime("%Y-%m-%d %H:%M:%S")


def log(msg: str) -> None:
    print(f"[{_stamp()}] {msg}", flush=True)


def warn(msg: str) -> None:
    print(f"[{_stamp()}] WARNING: {msg}", file=sys.stderr, flush=True)


def die(msg: str) -> "None":
    print(f"[{_stamp()}] ERROR: {msg}", file=sys.stderr, flush=True)
    sys.exit(1)


def limit(s: str, n: int) -> str:
    s = s or ""
    return s if len(s) <= n else s[:n]


def fof_upload_human_size(n: int) -> str:
    """fof/upload's File::human_filesize(), which its download widget shows: the unit comes from
    the number of digits (1,536,000 bytes is "MB"), the value is divided by a power of 1024 and
    printed with no decimals, a half rounding to even as PHP's sprintf does ("2.5kB" -> "2kB")."""
    units = ["B", "kB", "MB", "GB", "TB", "PB", "EB", "ZB", "YB"]
    factor = max(0, min((len(str(n)) - 1) // 3, len(units) - 1))
    value = (Decimal(n) / (Decimal(1024) ** factor)).quantize(Decimal(1), rounding=ROUND_HALF_EVEN)
    return f"{value}{units[factor]}"


def human_size(n: int) -> str:
    n = float(n or 0)
    for unit in ["B", "KB", "MB", "GB"]:
        if n < 1024 or unit == "GB":
            return f"{n:.0f}{unit}" if unit == "B" else f"{n:.1f}{unit}"
        n /= 1024
    return f"{n:.1f}GB"


def ascii_transliterate(s: str) -> str:
    """Best-effort port of Laravel's Str::ascii()."""
    normalized = unicodedata.normalize("NFKD", s or "")
    return normalized.encode("ascii", "ignore").decode("ascii")


def slugify(s: str) -> str:
    s = ascii_transliterate(s or "").lower()
    s = re.sub(r"[^a-z0-9]+", "-", s).strip("-")
    s = re.sub(r"-{2,}", "-", s)
    return s


def normalize_username(name: Optional[str], source_id: int) -> str:
    """Port of InvisionImporter::normalizeUsername()."""
    ascii_name = ascii_transliterate((name or "").strip())
    username = re.sub(r"[^A-Za-z0-9_-]+", "_", ascii_name)
    username = username.strip("_-")
    if username == "" or len(username) < 3 or username.isdigit():
        username = "user_" + username
    username = username[:30]
    return username if username.strip("_-") != "" else f"user_{source_id}"


_DEFAULT_TAG_COLOR = "#5b5bd6"


def color_or_default(c: Optional[str], default: str = _DEFAULT_TAG_COLOR) -> str:
    c = (c or "").strip()
    if re.match(r"^#?[0-9a-fA-F]{6}$", c):
        return c if c.startswith("#") else "#" + c
    return default


def group_color_from_prefix(prefix: Optional[str]) -> Optional[str]:
    m = re.search(r"color\s*:\s*(#[0-9a-fA-F]{3,8}|[a-zA-Z]+)", prefix or "")
    return m.group(1) if m else None


def utc_now() -> datetime:
    """Naive UTC "now" — MySQL DATETIME columns are naive, and this script
    assumes the target Flarum stores its own timestamps in UTC (the common
    default), so no tzinfo is attached."""
    return datetime.now(UTC).replace(tzinfo=None)


def utc_from_timestamp(ts: int) -> datetime:
    return datetime.fromtimestamp(ts, UTC).replace(tzinfo=None)


def to_datetime(v: Any) -> datetime:
    """Unix timestamp (or numeric-ish value) -> naive UTC datetime. Falls back
    to now() for anything unparseable, matching Src::ts()'s defensiveness."""
    if v is None or v == "":
        return utc_now()
    try:
        return utc_from_timestamp(int(v))
    except (TypeError, ValueError):
        pass
    for fmt in ("%Y-%m-%d %H:%M:%S", "%Y-%m-%dT%H:%M:%S", "%Y-%m-%d"):
        try:
            return datetime.strptime(str(v), fmt)
        except ValueError:
            continue
    return utc_now()


_BCRYPT_RE = re.compile(r"^\$2[aby]\$")


def convert_password_hash(source_hash: Optional[str]) -> str:
    """Copy bcrypt hashes straight across (Flarum/PHP password_verify()
    accepts $2a$/$2b$/$2y$ interchangeably); anything else becomes a random
    bcrypt hash, forcing that member to reset their password on first login —
    mirrors Src::password()."""
    h = source_hash or ""
    if _BCRYPT_RE.match(h):
        return h
    try:
        import bcrypt
    except ImportError:
        die("A source member has a non-bcrypt password and needs a randomised "
            "replacement, which requires: pip install bcrypt")
    random_secret = uuid.uuid4().hex + uuid.uuid4().hex
    return bcrypt.hashpw(random_secret.encode(), bcrypt.gensalt()).decode("ascii")


# ───────────────────────────── minimal PHP unserialize ────────────────────

class _PhpUnserializeError(ValueError):
    pass


def php_unserialize(data: bytes | str) -> Any:
    """Minimal decoder for PHP's serialize() format — enough to read the
    simple arrays IPS stores for moderator permissions and poll choices
    (N, b, i, d, s, a, O). Raises _PhpUnserializeError on anything else."""
    if isinstance(data, str):
        data = data.encode("utf-8", "surrogateescape")
    pos = 0

    def read_until(ch: bytes) -> bytes:
        nonlocal pos
        idx = data.index(ch, pos)
        chunk = data[pos:idx]
        pos = idx + 1
        return chunk

    def parse() -> Any:
        nonlocal pos
        kind = data[pos:pos + 1]
        if kind == b"N":
            pos += 2  # "N;"
            return None
        if kind == b"b":
            pos += 2
            val = read_until(b";")
            return val == b"1"
        if kind == b"i":
            pos += 2
            val = read_until(b";")
            return int(val)
        if kind == b"d":
            pos += 2
            val = read_until(b";")
            return float(val)
        if kind == b"s":
            pos += 2
            length = int(read_until(b":"))
            pos += 1  # opening quote
            val = data[pos:pos + length]
            pos += length
            pos += 2  # closing quote + ";"
            return val.decode("utf-8", "surrogateescape")
        if kind in (b"a", b"O"):
            is_obj = kind == b"O"
            pos += 2
            if is_obj:
                name_len = int(read_until(b":"))
                pos += 1
                pos += name_len
                pos += 2
            count = int(read_until(b":"))
            pos += 1  # "{"
            out: dict[Any, Any] = {}
            for _ in range(count):
                key = parse()
                value = parse()
                out[key] = value
            pos += 1  # "}"
            return out
        raise _PhpUnserializeError(f"Unsupported PHP serialize tag {kind!r}")

    return parse()


def decode_structured(value: Optional[str]) -> Any:
    """JSON first, then legacy PHP serialize() — port of
    InvisionImporter::decodeStructured()."""
    value = (value or "").strip()
    if value == "":
        return None
    try:
        return json.loads(value)
    except (json.JSONDecodeError, TypeError):
        pass
    try:
        return php_unserialize(value)
    except Exception:
        return None


# ───────────────────────────── MySQL connection wrapper ───────────────────

class MySQLConn:
    """Thin convenience wrapper around a pymysql connection: schema
    introspection + small query helpers used throughout the phases below."""

    def __init__(self, host: str, port: int, user: str, password: str, database: str, label: str,
                 autocommit: bool = True):
        self.label = label
        self.host, self.port, self.user, self.password, self.database = host, port, user, password, database
        self.autocommit = autocommit
        try:
            self.conn = pymysql.connect(
                host=host, port=port, user=user, password=password, database=database,
                charset="utf8mb4", cursorclass=pymysql.cursors.DictCursor, autocommit=autocommit,
                connect_timeout=10, read_timeout=None,
            )
        except pymysql.err.MySQLError as e:
            die(f"Could not connect to {label} database {database}@{host}:{port}: {e}")
        self._tables: dict[str, bool] = {}
        self._columns: dict[str, bool] = {}

    def commit(self) -> None:
        """No-op when autocommit is on (the source connection). On the
        target connection (autocommit=False — see main()) this is what
        actually makes a batch of writes durable: MySQL's default
        autocommit=True forces a synchronous, fsync'd commit on every single
        INSERT, which measured ~13ms/row against a standard-durability
        server in testing (transaction batching cut that to ~0.1ms/row).
        Call this every few hundred rows in any loop that
        writes a lot, and once at the end of every phase."""
        if not self.autocommit:
            self.conn.commit()

    def new_streaming_cursor(self):
        """A dedicated connection for a long-lived server-side (unbuffered)
        cursor, so ad-hoc lookup queries on self.conn don't collide with it."""
        return pymysql.connect(
            host=self.host, port=self.port, user=self.user, password=self.password, database=self.database,
            charset="utf8mb4", cursorclass=pymysql.cursors.SSDictCursor, autocommit=True, connect_timeout=10,
        )

    def table_exists(self, table: str) -> bool:
        if table not in self._tables:
            row = self.fetchone(
                "SELECT COUNT(*) c FROM information_schema.tables WHERE table_schema=%s AND table_name=%s",
                (self.database, table),
            )
            self._tables[table] = bool(row and row["c"])
        return self._tables[table]

    def column_exists(self, table: str, column: str) -> bool:
        key = f"{table}.{column}"
        if key not in self._columns:
            row = self.fetchone(
                "SELECT COUNT(*) c FROM information_schema.columns "
                "WHERE table_schema=%s AND table_name=%s AND column_name=%s",
                (self.database, table, column),
            )
            self._columns[key] = bool(row and row["c"])
        return self._columns[key]

    def fetchone(self, sql: str, params: tuple = ()) -> Optional[dict]:
        with self.conn.cursor() as cur:
            cur.execute(sql, params)
            return cur.fetchone()

    def fetchall(self, sql: str, params: tuple = ()) -> list[dict]:
        with self.conn.cursor() as cur:
            cur.execute(sql, params)
            return list(cur.fetchall())

    def count(self, sql: str, params: tuple = ()) -> int:
        row = self.fetchone(sql, params)
        return int(next(iter(row.values())) if row else 0)

    def execute(self, sql: str, params: tuple = ()) -> int:
        with self.conn.cursor() as cur:
            cur.execute(sql, params)
            return cur.rowcount

    def executemany(self, sql: str, seq_of_params: list[tuple]) -> int:
        if not seq_of_params:
            return 0
        with self.conn.cursor() as cur:
            cur.executemany(sql, seq_of_params)
            return cur.rowcount

    def insert(self, table: str, row: dict) -> int:
        cols = list(row.keys())
        placeholders = ", ".join(["%s"] * len(cols))
        sql = f"INSERT INTO `{table}` (" + ", ".join(f"`{c}`" for c in cols) + f") VALUES ({placeholders})"
        with self.conn.cursor() as cur:
            cur.execute(sql, tuple(row[c] for c in cols))
            return int(cur.lastrowid)

    def insert_many(self, table: str, rows: list[dict]) -> int:
        """One multi-row INSERT instead of one round trip per row. Returns
        the first row's auto-increment id; MySQL/MariaDB guarantee the rest
        are sequential from there for a single simple-insert statement with
        a literal VALUES list (verified empirically against MySQL 8.4) — safe here because this script is
        always the sole writer on a given target connection. All dicts in
        `rows` must have the same keys in the same order."""
        if not rows:
            return 0
        cols = list(rows[0].keys())
        row_sql = "(" + ", ".join(["%s"] * len(cols)) + ")"
        sql = (f"INSERT INTO `{table}` (" + ", ".join(f"`{c}`" for c in cols) + ") VALUES "
               + ", ".join([row_sql] * len(rows)))
        params: list = []
        for row in rows:
            params.extend(row[c] for c in cols)
        with self.conn.cursor() as cur:
            cur.execute(sql, params)
            return int(cur.lastrowid)

    def insert_ignore(self, table: str, row: dict) -> Optional[int]:
        cols = list(row.keys())
        placeholders = ", ".join(["%s"] * len(cols))
        sql = f"INSERT IGNORE INTO `{table}` (" + ", ".join(f"`{c}`" for c in cols) + f") VALUES ({placeholders})"
        with self.conn.cursor() as cur:
            cur.execute(sql, tuple(row[c] for c in cols))
            return int(cur.lastrowid) if cur.rowcount else None

    def update(self, table: str, set_row: dict, where_sql: str, where_params: tuple) -> int:
        cols = list(set_row.keys())
        assignments = ", ".join(f"`{c}`=%s" for c in cols)
        sql = f"UPDATE `{table}` SET {assignments} WHERE {where_sql}"
        with self.conn.cursor() as cur:
            cur.execute(sql, tuple(set_row[c] for c in cols) + where_params)
            return cur.rowcount

    def reconnect(self) -> None:
        """Re-establish the connection after it's been dropped (e.g. a
        transient network blip or a server-side timeout during a
        long-running migration) — used by `with_retries()`."""
        try:
            self.conn.close()
        except Exception:
            pass
        self.conn = pymysql.connect(
            host=self.host, port=self.port, user=self.user, password=self.password, database=self.database,
            charset="utf8mb4", cursorclass=pymysql.cursors.DictCursor, autocommit=self.autocommit,
            connect_timeout=10, read_timeout=None,
        )

    def close(self) -> None:
        try:
            self.conn.close()
        except Exception:
            pass


# MySQL error numbers that mean the connection itself is gone (client-side
# CR_CONN_HOST_ERROR/CR_SERVER_GONE_ERROR/CR_SERVER_LOST/CR_SERVER_LOST_EXTENDED;
# server-side shutdown, MariaDB's ER_CONNECTION_KILLED, MySQL 8's inactivity
# disconnect) or a transient lock conflict (lock wait timeout, deadlock) that a
# from-scratch retry of the phase clears. pymysql raises *all* of these as
# OperationalError -- but it raises plenty of data errors that way too (e.g.
# 1292 "Incorrect datetime value"), and retrying those just replays the same
# bad row five times before a misleading "Giving up" (see TODO.md history).
_RETRYABLE_MYSQL_ERRORS = {2003, 2006, 2013, 2055, 1053, 1927, 4031, 1205, 1213}


def is_retryable_db_error(e: Exception) -> bool:
    if isinstance(e, pymysql.err.InterfaceError):
        return True  # pymysql's "connection already closed" (InterfaceError(0, ''))
    if isinstance(e, pymysql.err.OperationalError):
        code = e.args[0] if e.args else None
        return not isinstance(code, int) or code in _RETRYABLE_MYSQL_ERRORS
    return False


def with_retries(fn, *args, retries: int = 5, delay: float = 5.0, **kwargs):
    """Run a phase function, automatically reconnecting and retrying it from
    scratch on a dropped database connection. Safe because every phase is
    itself idempotent (re-scans its source query and skips whatever the
    local state file already has checkpointed) — a mid-phase reconnect just
    means re-walking the rows already done a bit faster the second time.
    Any other database error (bad data, schema mismatch) is raised at once:
    retrying can't fix it."""
    last_error = None
    states = [a for a in list(args) + list(kwargs.values()) if isinstance(a, StateStore)]
    for state in states:
        state.phase_label = fn.__name__
    for attempt in range(1, retries + 1):
        try:
            return fn(*args, **kwargs)
        except (pymysql.err.OperationalError, pymysql.err.InterfaceError) as e:
            if not is_retryable_db_error(e):
                warn(f"{fn.__name__} failed with a database error that is not a lost "
                     f"connection, so it was not retried: {e}")
                raise
            last_error = e
            if attempt == retries:
                break
            warn(f"Database connection lost ({e}); reconnecting and retrying "
                 f"(attempt {attempt}/{retries})...")
            time.sleep(delay)
            # Every current call site passes its MySQLConn(s) positionally, but
            # scan kwargs too so a future call site using dst=dst/src=src etc.
            # doesn't silently retry against a dead connection.
            for arg in list(args) + list(kwargs.values()):
                if isinstance(arg, MySQLConn):
                    try:
                        arg.reconnect()
                    except Exception as reconnect_error:
                        warn(f"Reconnect to {arg.label} failed: {reconnect_error}")
            # The lost connection took MySQL's uncommitted batch with it, and reconnecting dropped
            # any other connection's. The state file's matching rows (id maps, assets) are only
            # pending too, and its own connection would see them on the retry and skip rows MySQL
            # never kept: discard them. Unless the connection died *during* checkpoint()'s commit,
            # which may have landed: then the target's marker says which, and if it can't be read
            # the run stops rather than guess (the next run's startup check settles it).
            for state in states:
                in_flight, state.pending_commit = state.pending_commit, None
                if in_flight is not None:
                    try:
                        marker = read_checkpoint_marker(in_flight)
                    except Exception:
                        raise e
                    if marker is not None and marker[0] >= state._staged_seq:
                        state.flush()
                        continue
                state.rollback()
    raise RuntimeError(f"Giving up after {retries} attempts: {last_error}") from last_error


# Flarum `settings` key holding "<checkpoint number> <phase function>", written in the same MySQL
# transaction as each checkpointed batch (see checkpoint()).
CHECKPOINT_SETTING = "ipb_to_flarum.checkpoint"


def read_checkpoint_marker(dst: MySQLConn) -> Optional[tuple[int, str]]:
    """The target's checkpoint marker as (number, phase), or None if it has none."""
    if not dst.table_exists("settings"):
        return None
    row = dst.fetchone("SELECT value FROM settings WHERE `key`=%s", (CHECKPOINT_SETTING,))
    if not row or not row.get("value"):
        return None
    number, _, label = str(row["value"]).partition(" ")
    return (int(number), label) if number.isdigit() else None


def checkpoint(dst: MySQLConn, state: StateStore) -> None:
    """Commit a batch of writes. Order matters: MySQL first, then the local
    state file, so the state file is never *ahead* of the target (which would
    wrongly mark rows done that a rollback actually discarded).
    Call this every few hundred rows in any loop that writes a lot.

    A crash *between* the two commits would leave the target one batch ahead,
    and a resume would insert that batch again. So each checkpoint's number
    goes into the target (CHECKPOINT_SETTING, in the batch's own transaction,
    so it commits or rolls back with it) and into the state file (with its
    commit): check_state_matches_target() compares them at startup, and
    with_retries() reads the marker to settle a commit that failed mid-way."""
    seq = state.checkpoint_seq + 1
    if dst.table_exists("settings"):
        dst_set_setting(dst, CHECKPOINT_SETTING, f"{seq} {state.phase_label}".strip())
    state.stage_checkpoint_seq(seq)
    state.pending_commit = dst
    dst.commit()
    state.flush()
    state.pending_commit = None


def check_state_matches_target(dst: MySQLConn, state: StateStore) -> None:
    """Stop before resuming when the state file and the target disagree (see checkpoint())."""
    marker = read_checkpoint_marker(dst)
    target_seq, label = marker if marker else (0, "")
    if target_seq == state.checkpoint_seq:
        return
    if target_seq == state.checkpoint_seq + 1 and label == "migrate_posts":
        # The posts phase finds rows it already wrote by (discussion, number) and adopts them.
        warn("The target holds one posts batch the state file never recorded (the last run "
             "stopped between its two commits); the posts phase will adopt those rows.")
        state.stage_checkpoint_seq(target_seq)
        state.flush()
        return
    if target_seq > state.checkpoint_seq:
        die(f"The Flarum database is ahead of the state file ({state.path}): it holds "
            f"{target_seq - state.checkpoint_seq} committed batch(es) the state file has no record of"
            + (f", the last written by {label}" if label else "") + ". Resuming would insert them "
            "again. This happens when a run is killed between its MySQL and state-file commits, "
            "or the state file was deleted or belongs to another target. Start again with a fresh "
            "Flarum database and a new state file.")
    die(f"The state file ({state.path}) records more than the Flarum database holds "
        f"(checkpoint {state.checkpoint_seq} against the target's {target_seq}): the database was "
        "probably reset or restored, or the state file belongs to another target. Resuming would "
        "skip rows that aren't there. Use a new state file with a fresh database, or the pair that "
        "belong together.")


# ───────────────────────────── local SQLite state store ───────────────────

class StateStore:
    """Local checkpoint database: source->target id maps, attachment copy
    state, and a diagnostics log — the standalone-script equivalent of the
    PHP tool's importer_map / importer_assets / importer_diagnostics tables,
    kept outside the Flarum database since this script doesn't run inside it."""

    def __init__(self, path: str):
        self.path = path
        self.db = sqlite3.connect(path)
        self.db.execute("PRAGMA journal_mode=WAL")
        self.db.executescript(
            """
            CREATE TABLE IF NOT EXISTS id_map (
                kind TEXT NOT NULL, source_id TEXT NOT NULL, target_id INTEGER NOT NULL,
                PRIMARY KEY (kind, source_id)
            );
            CREATE TABLE IF NOT EXISTS assets (
                kind TEXT NOT NULL, source_id TEXT NOT NULL,
                final_path TEXT, expected_size INTEGER, expected_sha256 TEXT,
                state TEXT NOT NULL, target_id INTEGER,
                PRIMARY KEY (kind, source_id)
            );
            CREATE TABLE IF NOT EXISTS diagnostics (
                id INTEGER PRIMARY KEY AUTOINCREMENT, phase TEXT, severity TEXT, code TEXT,
                source_kind TEXT, source_id TEXT, target_id INTEGER, message TEXT,
                context TEXT, created_at TEXT
            );
            CREATE TABLE IF NOT EXISTS phase_done (
                phase TEXT PRIMARY KEY, finished_at TEXT
            );
            CREATE TABLE IF NOT EXISTS meta (
                key TEXT PRIMARY KEY, value TEXT
            );
            """
        )
        self.db.commit()
        self._diag_counts: dict[str, int] = {}
        row = self.db.execute("SELECT value FROM meta WHERE key='checkpoint_seq'").fetchone()
        # The last checkpoint committed here, and the one staged for the next commit.
        self.checkpoint_seq = int(row[0]) if row else 0
        self._staged_seq = self.checkpoint_seq
        # Set by with_retries() to the phase function running; recorded in the target's marker.
        self.phase_label = ""
        # The target connection whose commit is in flight (checkpoint()), for with_retries().
        self.pending_commit: Optional[MySQLConn] = None

    def stage_checkpoint_seq(self, seq: int) -> None:
        self.db.execute("INSERT OR REPLACE INTO meta (key, value) VALUES ('checkpoint_seq', ?)", (str(seq),))
        self._staged_seq = seq

    def get_map(self, kind: str, source_id: Any) -> Optional[int]:
        row = self.db.execute(
            "SELECT target_id FROM id_map WHERE kind=? AND source_id=?", (kind, str(source_id))
        ).fetchone()
        return int(row[0]) if row else None

    def get_map_many(self, kind: str, source_ids: Iterable[Any]) -> dict[str, int]:
        ids = [str(i) for i in source_ids]
        out: dict[str, int] = {}
        for chunk_start in range(0, len(ids), 500):
            chunk = ids[chunk_start:chunk_start + 500]
            if not chunk:
                continue
            qmarks = ",".join("?" * len(chunk))
            rows = self.db.execute(
                f"SELECT source_id, target_id FROM id_map WHERE kind=? AND source_id IN ({qmarks})",
                (kind, *chunk),
            ).fetchall()
            for source_id, target_id in rows:
                out[source_id] = int(target_id)
        return out

    def put_map(self, kind: str, source_id: Any, target_id: int) -> None:
        # No per-call commit — SQLite's own fsync-per-commit cost is just as
        # real as MySQL's (see MySQLConn.commit()'s docstring), and this is
        # called once per row in the biggest loops. Callers are responsible
        # for calling flush() periodically (every few hundred rows) *after*
        # committing the corresponding MySQL writes, and phase functions
        # always end with mark_phase_done(), which flushes unconditionally.
        self.db.execute(
            "INSERT OR REPLACE INTO id_map (kind, source_id, target_id) VALUES (?, ?, ?)",
            (kind, str(source_id), int(target_id)),
        )

    def flush(self) -> None:
        self.db.commit()
        self.checkpoint_seq = self._staged_seq

    def rollback(self) -> None:
        """Discard everything since the last flush() (see with_retries())."""
        self.db.rollback()
        self._staged_seq = self.checkpoint_seq

    def get_asset(self, kind: str, source_id: Any) -> Optional[sqlite3.Row]:
        self.db.row_factory = sqlite3.Row
        row = self.db.execute(
            "SELECT * FROM assets WHERE kind=? AND source_id=?", (kind, str(source_id))
        ).fetchone()
        self.db.row_factory = None
        return row

    def put_asset(self, kind: str, source_id: Any, **fields: Any) -> None:
        existing = self.get_asset(kind, source_id)
        if existing is None:
            cols = ["kind", "source_id"] + list(fields.keys())
            vals = [kind, str(source_id)] + list(fields.values())
            placeholders = ",".join("?" * len(cols))
            self.db.execute(
                f"INSERT INTO assets ({','.join(cols)}) VALUES ({placeholders})", vals
            )
        else:
            assignments = ",".join(f"{k}=?" for k in fields.keys())
            self.db.execute(
                f"UPDATE assets SET {assignments} WHERE kind=? AND source_id=?",
                list(fields.values()) + [kind, str(source_id)],
            )

    def phase_is_done(self, phase: str) -> bool:
        row = self.db.execute("SELECT 1 FROM phase_done WHERE phase=?", (phase,)).fetchone()
        return row is not None

    def mark_phase_done(self, phase: str) -> None:
        self.db.execute(
            "INSERT OR REPLACE INTO phase_done (phase, finished_at) VALUES (?, ?)",
            (phase, utc_now().isoformat()),
        )
        self.flush()

    def diagnostic(self, phase: str, severity: str, code: str, message: str,
                    source_kind: Optional[str] = None, source_id: Any = None,
                    target_id: Optional[int] = None, context: Optional[dict] = None) -> None:
        key = f"{phase}:{severity}:{code}"
        self._diag_counts[key] = self._diag_counts.get(key, 0) + 1
        self.db.execute(
            "INSERT INTO diagnostics (phase, severity, code, source_kind, source_id, target_id, "
            "message, context, created_at) VALUES (?,?,?,?,?,?,?,?,?)",
            (phase, severity, code, source_kind, None if source_id is None else str(source_id),
             target_id, message, json.dumps(context) if context else None,
             utc_now().isoformat()),
        )
        if severity == "warning" and self._diag_counts[key] <= 3:
            warn(f"[{phase}] {code}: {message}" + (f" ({context})" if context else ""))

    def summary(self) -> dict[str, int]:
        rows = self.db.execute(
            "SELECT severity, code, COUNT(*) c FROM diagnostics GROUP BY severity, code"
        ).fetchall()
        return {f"{sev}:{code}": c for sev, code, c in rows}

    def report(self, sample_limit: int = 6) -> list[dict]:
        """Grouped diagnostics with a handful of concrete examples each, for
        the end-of-run report. A bare `code: count` tally can't tell an
        operator *which* topic got excluded or *whose* username changed, and
        those are exactly the things worth acting on before going live —
        so this carries real source ids and messages up into the output
        rather than leaving them only in the state file."""
        groups = self.db.execute(
            "SELECT severity, code, phase, COUNT(*) c FROM diagnostics "
            "GROUP BY severity, code, phase "
            "ORDER BY CASE severity WHEN 'warning' THEN 0 WHEN 'info' THEN 1 ELSE 2 END, code"
        ).fetchall()
        out = []
        for severity, code, phase, count in groups:
            samples = self.db.execute(
                "SELECT source_kind, source_id, target_id, message FROM diagnostics "
                "WHERE severity=? AND code=? AND phase=? ORDER BY id LIMIT ?",
                (severity, code, phase, sample_limit),
            ).fetchall()
            out.append({
                "severity": severity, "code": code, "phase": phase, "count": count,
                "samples": [{"source_kind": k, "source_id": i, "target_id": t, "message": m}
                            for k, i, t, m in samples],
            })
        return out

    def close(self) -> None:
        self.db.close()


# ───────────────────────────── HTML cleaning (ipsHtml port) ───────────────

# An HTML tag's attribute region, matched so that a `>` *inside a quoted
# attribute value* doesn't end it. IPS stores exactly that: an unresolved
# template token as the lazy-load placeholder src, e.g.
#     <iframe src="<___base_url___>/applications/core/interface/index.html"
#             data-embed-src="https://www.youtube-nocookie.com/embed/ID">
# A plain `[^>]*` stops at the token's own `>`, which cut the match off before
# `data-embed-src` and left the rest of the tag behind as visible body text
# (337 real iframes -- see rewrite_media_embeds). The bare-character branch
# excludes quotes so each position has exactly one applicable alternative:
# an ambiguous `[^>]` branch here would backtrack exponentially on a tag that
# never terminates.
_TAG_ATTRS = r"""(?:[^>"']|"[^"]*"|'[^']*')*"""

_SCRIPT_RE = re.compile(rf"<script\b{_TAG_ATTRS}>.*?</script>", re.IGNORECASE | re.DOTALL)
_DANGEROUS_TAG_RE = re.compile(
    rf"<(iframe|object|embed|style|link|meta)\b{_TAG_ATTRS}>.*?</\1>", re.IGNORECASE | re.DOTALL
)
_DANGEROUS_SELFCLOSE_RE = re.compile(
    rf"<(iframe|object|embed|style|link|meta)\b{_TAG_ATTRS}/?>", re.IGNORECASE | re.DOTALL
)
# Quote-aware matching can't see a tag with an *unterminated* quote, which the
# old `[^>]*` form did match (up to the first `>`). These keep that reach, and
# run as a second pass so nothing the sanitizer used to strip stops being
# stripped -- this is a security boundary, so it only ever widens.
_SCRIPT_LOOSE_RE = re.compile(r"<script\b[^>]*>.*?</script>", re.IGNORECASE | re.DOTALL)
_DANGEROUS_TAG_LOOSE_RE = re.compile(
    r"<(iframe|object|embed|style|link|meta)\b[^>]*>.*?</\1>", re.IGNORECASE | re.DOTALL
)
_DANGEROUS_SELFCLOSE_LOOSE_RE = re.compile(
    r"<(iframe|object|embed|style|link|meta)\b[^>]*/?>", re.IGNORECASE | re.DOTALL
)
_ON_ATTR_DQ_RE = re.compile(r'\son\w+\s*=\s*"[^"]*"', re.IGNORECASE)
_ON_ATTR_SQ_RE = re.compile(r"\son\w+\s*=\s*'[^']*'", re.IGNORECASE)
_JS_HREF_RE = re.compile(r'(href|src)\s*=\s*"\s*javascript:[^"]*"', re.IGNORECASE)

# ── embedded third-party content (YouTube, Vimeo, Spotify, …) ─────────────
#
# IPS stores an embed as an <iframe>, which the sanitizer above strips for
# obvious reasons -- correctly, but the result was that the *whole embed
# disappeared*, and a post whose only content was a video migrated as an
# empty post. 5,948 posts in the validated dataset contain one.
#
# Flarum core can't render an embed: `flarum/embed` is for embedding Flarum
# discussions in other sites, and the standalone s9e MediaEmbed extension
# (`s9e/flarum-ext-mediaembed`) never got past Flarum 1.x. fof/formatting
# (2.x) does ship s9e's MediaEmbed plugin as one of its switchable plugins,
# so YouTube, Vimeo and the providers in _MEDIA_EMBED_SITES become real
# MediaEmbed tags and play where it's on (see below and README.md). Everything else,
# and every provider without it, becomes a real, clickable link to what was
# embedded -- which is what the author pasted in the first place.
#
# The URL is recoverable from three different real shapes, all present in
# the data:
#   * `data-embed-src="https://www.youtube-nocookie.com/embed/<id>?…"`
#     (the common modern one; `src` is a lazy-load placeholder pointing at
#     IPS's own `interface/index.html`)
#   * `src="https://www.youtube.com/embed/<id>"` (older posts)
#   * IPS's own oEmbed proxy, which carries the real target in a query
#     parameter: `…controller=embed&url=https://open.spotify.com/album/…`
# Measured across every iframe in the dataset: 6,406 of 6,716 (95.4%) yield
# a URL. The remaining 310 carry no URL in any attribute and are dropped as
# before -- there is nothing to recover.
_IFRAME_RE = re.compile(rf"<iframe\b{_TAG_ATTRS}>(?:\s*</iframe>)?", re.IGNORECASE)
_IFRAME_SRC_RE = re.compile(r'(data-embed-src|src)\s*=\s*"([^"]*)"', re.IGNORECASE)
_IFRAME_TITLE_RE = re.compile(r'\btitle\s*=\s*"([^"]*)"', re.IGNORECASE)
_IPS_EMBED_PLACEHOLDER = "/applications/core/interface/"
_YOUTUBE_EMBED_RE = re.compile(
    r"^https?://(?:www\.)?youtube(?:-nocookie)?\.com/embed/([A-Za-z0-9_-]{6,})", re.IGNORECASE)
_VIMEO_EMBED_RE = re.compile(r"^https?://player\.vimeo\.com/video/(\d+)", re.IGNORECASE)
_TWITCH_EMBED_RE = re.compile(r"^https?://player\.twitch\.tv/\?video=v?(\d+)", re.IGNORECASE)


# s9e MediaEmbed tag names for the providers this script can identify with
# certainty from an IPS embed URL (the id is right there in the path). Every
# provider here or in _MEDIA_EMBED_SITES is identified exactly as s9e does it:
# a guessed tag name or id would produce a *broken player* on a forum that has
# MediaEmbed enabled, which is worse than the plain link it would otherwise get.
_EMBED_PROVIDER_TAGS = {"youtube": "YOUTUBE", "vimeo": "VIMEO"}

# Other providers s9e's MediaEmbed (the MediaPack fof/formatting enables) recognises, as
# site -> (hosts, extract regexps). Copied verbatim from s9e/TextFormatter 2.19.3's site
# definitions (the version Flarum 2.0.1 resolves), with PHP's (?'name' groups as (?P<name>, and
# re.A so \w means what it means to PCRE. Each runs on the URL alone: s9e also fetches the page
# for a few link forms (share and short links, a SoundCloud track's numeric id), but the tag it
# makes without that renders the same player. media_embed_tag() applies them as s9e's own
# MediaEmbed\Parser does, so the tag is the one Flarum would store for that bare URL.
_MEDIA_EMBED_SITES: dict[str, tuple[tuple[str, ...], tuple[re.Pattern, ...]]] = {
    "soundcloud": (('soundcloud.com',), (
        re.compile(r"https?://(?:api\.)?soundcloud\.com/(?!pages/)(?P<id>[-/\w]+/[-/\w]+|^[^/]+/[^/]+$)", re.A | re.I),
        re.compile(r"api\.soundcloud\.com/playlists/(?P<playlist_id>\d+)", re.A),
        re.compile(r"api\.soundcloud\.com/tracks/(?P<track_id>\d+)(?:\?secret_token=(?P<secret_token>[-\w]+))?", re.A),
        re.compile(r"soundcloud\.com/(?!playlists/|tracks/)[-\w]+/(?:sets/)?[-\w]+/(?=s-)(?P<secret_token>[-\w]+)", re.A),
    )),
    "instagram": (('instagram.com',), (
        re.compile(r"instagram\.com/(?!share/)(?:[.\w]+/)?(?:p|reel|tv)/(?P<id>[-\w]+)", re.A),
    )),
    "facebook": (('facebook.com', 'fb.watch'), (
        re.compile(r"facebook\.com/.*?(?:fbid=|/permalink/|\?v=)(?P<id>\d+)", re.A),
        re.compile(r"facebook\.com/(?P<user>[.\w]+)/(?P<type>[pv])(?:ost|ideo)s?/(?:[-%.\w]+/)?(?P<id>\d+)\b", re.A),
        re.compile(r"facebook\.com/video/(?=post|video)(?P<type>[pv])", re.A),
        re.compile(r"facebook\.com/events/(?P<id>\d+)\b(?!/permalink)", re.A),
        re.compile(r"facebook\.com/watch/\?(?P<type>[pv])=", re.A),
        re.compile(r"facebook.com/groups/[^/]*/(?P<type>p)osts/(?P<id>\d+)", re.A),
        re.compile(r"facebook\.com/(?P<user>[.\w]+)/posts/pfbid(?P<pfbid>\w+)", re.A),
        re.compile(r"facebook\.com/permalink\.php\?story_fbid=(?:(?P<id>\d+)|pfbid(?P<pfbid>\w+))&id=(?P<page_id>\d+)", re.A),
        re.compile(r"facebook\.com/(?P<type>r)eel/(?P<id>\d+)", re.A),
    )),
    "spotify": (('link.tospotify.com', 'open.spotify.com', 'play.spotify.com', 'spotify.link'), (
        re.compile(r"(?:open|play)\.spotify\.com/(?:intl-\w+/|user/[-.\w]+/)*(?P<id>(?:album|artist|episode|playlist|show|track)(?:[:/][-.\w]+)+)", re.A),
    )),
    "mixcloud": (('mixcloud.com',), (
        re.compile(r"mixcloud\.com/(?!categories|tag)(?P<id>[-\w]+/[^/&]+)/", re.A),
    )),
    "twitter": (('twitter.com', 'x.com'), (
        re.compile(r"(?:twitter|x)\.com/(?:#!/|i/)?\w+/(?:status(?:es)?|tweet)/(?P<id>\d+)", re.A),
    )),
    "reddit": (('reddit.com',), (
        re.compile(r"(?P<id>\w+/comments/\w+(?:/\w+/\w+)?)", re.A),
    )),
    "flickr": (('flic.kr', 'flickr.com'), (
        re.compile(r"flickr\.com/photos/[^/]+/(?P<id>\d+)", re.A),
        re.compile(r"flic\.kr/(?!p/)[^/]+/(?P<id>\d+)", re.A),
    )),
    "twitch": (('twitch.tv',), (
        re.compile(r"twitch\.tv/(?:videos|\w+/v)/(?P<video_id>\d+)?", re.A),
        re.compile(r"www\.twitch\.tv/(?!videos/)(?P<channel>\w+)(?:/clip/(?P<clip_id>[-\w]+))?", re.A),
        re.compile(r"t=(?P<t>(?:(?:\d+h)?\d+m)?\d+s)", re.A),
        re.compile(r"clips\.twitch\.tv/(?:(?P<channel>\w+)/)?(?P<clip_id>[-\w]+)", re.A),
    )),
    "kickstarter": (('kickstarter.com',), (
        re.compile(r"kickstarter\.com/projects/(?P<id>[^/]+/[^/?]+)(?:/widget/(?:(?P<card>card)|(?P<video>video)))?", re.A),
    )),
    "imgur": (('imgur.com',), (
        re.compile(r"imgur\.com/(?P<id>(?:a|gallery)/\w+)", re.A),
        re.compile(r"i\.imgur\.com/(?P<id>\w{5,7})[lms]?\.", re.A),
        re.compile(r"imgur\.com/(?!upload\b)(?P<id>\w+)(?![\w./])", re.A),
    )),
}
_MEDIA_EMBED_HOSTS = {host: site for site, (hosts, _) in _MEDIA_EMBED_SITES.items() for host in hosts}


def media_embed_tag(url: str) -> Optional[tuple[str, dict[str, str]]]:
    """`(TAG, attributes)` of the s9e MediaEmbed tag for one of _MEDIA_EMBED_SITES' URLs, or None.
    Mirrors s9e's MediaEmbed parser: the site is found from the host or its parent domains,
    every one of its regexps runs against the URL with later captures overwriting earlier ones,
    and a URL that yields no attribute makes no tag."""
    m = re.match(r"https?://([^/]+)", url.lower())
    host = m.group(1) if m else ""
    while host and host not in _MEDIA_EMBED_HOSTS:
        host = re.sub(r"^[^.]*.", "", host, count=1)
    if not host:
        return None
    site = _MEDIA_EMBED_HOSTS[host]
    attributes: dict[str, str] = {}
    for regexp in _MEDIA_EMBED_SITES[site][1]:
        found = regexp.search(url)
        if found:
            attributes.update({k: v for k, v in found.groupdict().items() if v})
    return (site.upper(), attributes) if attributes else None


def canonical_embed_url(url: str) -> str:
    """Turn a provider's *embed* URL back into the human one someone would
    actually paste, so the migrated link is shareable rather than an iframe
    endpoint."""
    m = _YOUTUBE_EMBED_RE.match(url)
    if m:
        return f"https://www.youtube.com/watch?v={m.group(1)}"
    m = _VIMEO_EMBED_RE.match(url)
    if m:
        return f"https://vimeo.com/{m.group(1)}"
    m = _TWITCH_EMBED_RE.match(url)
    if m:
        return f"https://www.twitch.tv/videos/{m.group(1)}"
    return url


def embed_provider(url: str) -> Optional[tuple[str, str]]:
    """`(provider, id)` for an embed URL whose media id is unambiguous."""
    m = _YOUTUBE_EMBED_RE.match(url) or re.match(
        r"^https?://(?:www\.)?youtube\.com/watch\?v=([A-Za-z0-9_-]{6,})", url, re.IGNORECASE)
    if m:
        return "youtube", m.group(1)
    m = _VIMEO_EMBED_RE.match(url) or re.match(
        r"^https?://(?:www\.)?vimeo\.com/(\d+)", url, re.IGNORECASE)
    if m:
        return "vimeo", m.group(1)
    return None


def embed_iframe_url(tag: str) -> Optional[str]:
    """The real target of one IPS embed <iframe>, or None if it carries no
    recoverable URL."""
    found: dict[str, str] = {}
    for attr, value in _IFRAME_SRC_RE.findall(tag):
        found.setdefault(attr.lower(), html_unescape(value).strip())
    for attr in ("data-embed-src", "src"):
        url = found.get(attr, "")
        if not url or _IPS_EMBED_PLACEHOLDER in url:
            continue
        if "controller=embed" in url and "url=" in url:
            # IPS's own oEmbed proxy -- the real target is the `url` param.
            url = urllib_unquote(url.split("url=", 1)[1]).strip()
        internal = internal_link_placeholder(url)
        if internal:
            return internal       # an embedded topic/post of this forum (see IPS_BASE_URL_TOKEN)
        if not url.lower().startswith(("http://", "https://")):
            continue          # relative, or an unresolved IPS template token
        return canonical_embed_url(url)
    return None


def rewrite_media_embeds(html: str) -> str:
    """Replace every embed <iframe> with a plain link to what it embedded,
    *before* the sanitizer removes iframes outright. Emits only an <a> with
    an http(s) href or an internal_link_placeholder() token (which the
    internal-links phase turns into an http(s) URL on this forum, or
    unwraps), so it can't reintroduce anything the sanitizer exists to
    strip."""
    if "<iframe" not in html and "<IFRAME" not in html.upper():
        return html

    def replace(match: re.Match) -> str:
        tag = match.group(0)
        url = embed_iframe_url(tag)
        if not url:
            return ""
        title = _IFRAME_TITLE_RE.search(tag)
        label = (html_unescape(title.group(1)).strip() if title else "") or url
        provider = embed_provider(url)
        # Read back by _render_inline() to wrap the link in a real s9e MediaEmbed tag.
        # Deliberately not `data-*`, since _clean_ips_dom() strips every data attribute; they
        # carry no meaning to any parser and are gone by the time content is stored. For the
        # other providers only the site is marked: the tag's attributes are worked out again
        # from the link itself (media_embed_tag()), never taken from markup.
        if provider:
            marker = f' embed-provider="{provider[0]}" embed-id="{html_escape(provider[1], quote=True)}"'
        else:
            media = media_embed_tag(url)
            marker = f' embed-provider="{media[0].lower()}"' if media else ""
        if marker and _MEDIA_EMBED_AVAILABLE:
            # MediaEmbed re-embeds only a bare URL: `[title](url)` saves back as a plain link.
            label = url
        return (f'<a href="{html_escape(url, quote=True)}"{marker}>'
                f"{html_escape(label, quote=False)}</a>")

    return _IFRAME_RE.sub(replace, html)

# IPS's own unresolved template tokens, e.g. `<fileStore.core_Emoticons>/...`
# — these are substituted by IPS's live renderer, never stored resolved.
_IPS_TEMPLATE_TOKEN_RE = re.compile(r"^<[A-Za-z_][\w.]*>")
# An image source Flarum can show: http(s) or protocol-relative. Anything else is dropped (see
# _clean_ips_dom) and refused again at render time (_render_inline).
# --https-images: store an image's `http://` address as `https://`. Browsers on an https forum upgrade
# such images themselves (Chrome, Edge and Firefox do, and never fall back to http), so this changes
# what's stored rather than what most members see; links are left alone. Set from main().
_UPGRADE_HTTP_IMAGES = False


def set_upgrade_http_images(on: bool) -> None:
    global _UPGRADE_HTTP_IMAGES
    _UPGRADE_HTTP_IMAGES = bool(on)


_IMAGE_SRC_RE = re.compile(r"^(?:https?:)?//[^\s/]", re.IGNORECASE)
# An image address typed without its scheme (`www.example.org/a.jpg`).
_SCHEMELESS_IMAGE_SRC_RE = re.compile(r"^www\.[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)+/\S*$", re.IGNORECASE)
# An IPS 3 template placeholder left in content (`{option}`, `{SMILIES_PATH}`).
_IPS_PLACEHOLDER_TEXT_RE = re.compile(r"\{[A-Za-z_]+\}")

# Classic IPS emoticons (`core_emoticons.typed`, e.g. ":lol:", "(Y)", "<3")
# are custom images this tool has no way to carry across by default — same
# root cause as stock fof/reactions' custom icons (see README.md): there's no
# uploaded-file path for small built-in theme graphics like this, and no
# universal shortcode standard to resolve them against regardless. Real
# *modern* IPS emoji (picked from its own emoji picker) are a completely
# different, unrelated mechanism -- stored as a literal Unicode character
# directly in a `<span class="ipsEmoji">` (confirmed against real posts in
# the validated dataset, e.g. `<span class="ipsEmoji">😂</span>`), which
# already passes through this script's cleaning untouched (an unrecognized
# `<span>` unwraps to its own text content, already real Unicode) and
# renders correctly in Flarum via its own bundled `flarum/emoji` extension
# (confirmed default-enabled on both 1.8.19 and 2.0 -- checked directly
# against the real `flarum/flarum` skeleton's composer.json, not assumed:
# `flarum/emoji` is a bundled dependency there, same tier as `flarum/tags`).
#
# This table instead covers the *classic*, alt-text-only kind
# (`<img data-emoticon alt=":lol:">`) — mapping the common, unambiguous
# shortcodes to the real Unicode emoji character they clearly correspond
# to, so they render the same well-known way (via that same `flarum/emoji`
# pipeline) instead of surviving as literal, un-rendered shortcode text.
# Deliberately not exhaustive: built directly from a real site's
# ~72-shortcode `core_emoticons` vocabulary, but only the ones with an
# obvious, confident match are included here — ambiguous/joke/site-specific
# ones (e.g. "(6)", "(8)", ":mrgreen:", ":giggidy:") are left unmapped,
# falling back to the shortcode text unchanged, same as before this table
# existed, rather than guessing wrong.
_EMOTICON_EMOJI = {
    ":)": "🙂", ":-)": "🙂", ":(": "🙁", ":-(": "🙁", ":d": "😀", ":-d": "😀",
    ";)": "😉", ";-)": "😉", ":p": "😛", ":-p": "😛", ":o": "😮", ":-o": "😮",
    ":$": "😳", ":|": "😐", ":-|": "😐", ":s": "😖", "x)": "😆", "8-)": "😎",
    "<3": "❤️", "</3": "💔", ":@": "😠", "(y)": "👍", "(n)": "👎",
    ":lol:": "😂", ":kiss:": "😘", ":in-love:": "😍", ":yawn:": "🥱",
    ":sick:": "🤢", ":worship:": "🙏", ":dance:": "💃", ":bye:": "👋",
    ":victory:": "✌️", ":facepalm:": "🤦", ":eyeroll:": "🙄", ":drool:": "🤤",
    ":surprise:": "😲", ":dazed:": "😵", ":giggle:": "🤭", ":highfive:": "🙌",
    ":curse:": "🤬", ":stop:": "✋", ":moneymouth:": "🤑", ":shut-mouth:": "🤐",
    ":disappointed:": "😞", ":dissapoint:": "😞",
    # Second pass, driven by `core_emoticons.image` rather than by reading
    # the shortcode alone. Every entry below is one of IPS's *stock* shipped
    # emoticons (`emoticons/default_<name>.png`), so the filename states the
    # intended meaning outright -- `:-L` is opaque, `default_dont-know.png`
    # is not. That makes these safe to map on any IPS site, not just this
    # one, which is what made them worth adding after the previous pass
    # deliberately left "ambiguous" shortcodes alone.
    "^o)": "😏",            # default_sarcastic
    ":-!": "😬",            # default_foot-in-mouth
    ":-?": "🤔",            # default_thinking
    ":-c": "🤙",            # default_call-me
    ":-l": "🤷",            # default_dont-know
    ":-ss": "😰",           # default_nailbiting
    ":'(": "😢",            # default_crying
    ":{": "😕",             # default_sidefrown
    ":*": "🤫",             # default_secret -- IPS's own image is a finger
                            # to the lips, not the kiss ":*" usually means
    ":b": "😈",             # default_sinister
    ":bulgy-eyes:": "😳",   # default_bulgy-eyes
    ":desire:": "😍",       # default_desire
    ":eat:": "😋",          # default_eat
    ":excruciating:": "😣", # default_excruciating
    ":g": "😫",             # default_doh
    ":mrgreen:": "😁",      # default_smile-big
    ":quiet:": "🤫",        # default_quiet
    "(6)": "😈",            # default_devil
    "(8)": "🎵",            # default_musical-note
    "(yn)": "🤞",           # default_fingers-crossed
    "[-x": "🙅",            # default_shame
    "[:-}": "🎶",           # default_music
    "#:-s": "😅",           # default_sweat
    "<:d": "🥳",            # default_party
    "=d>": "👏",            # default_clap
    "~x(": "😩",            # default_at-wits-end
    "b-(": "🤕",            # default_beat-up
}


# Populated by migrate_custom_emoji() (--with-custom-emoji) with every
# shortcode a real `custom_emojis` row now exists for -- a module-level
# lookup, not threaded through clean_and_render()'s existing `mode` chain,
# because this isn't a rendering-mode choice the way rich/plain/rich-editable
# is: it's "does a real migrated asset exist for this exact shortcode,"
# resolved once (this phase runs before any post/signature/PM content is
# rendered) and read many times, the same shape of concern
# `_pillow_warning_shown` already covers elsewhere in this script. Checked
# by _clean_ips_dom() before falling back to guess_emoticon_emoji()'s
# Unicode approximation. Empty (hence always falling through to the
# Unicode/plain-text path, unchanged behavior) unless that flag is passed.
_MIGRATED_EMOJI_SHORTCODES: dict[str, str] = {}

# Set by configure_formatting_plugins() when fof/formatting is installed and
# enabled on the target. Same shape of module-level concern as
# _MIGRATED_EMOJI_SHORTCODES above -- not a rendering *mode* choice, but "does
# the target have a real destination for this content," resolved once before
# any content renders and read many times.
#
# It gates tables specifically, and unlike the <YOUTUBE>/<VIMEO> MediaEmbed
# tags (which this script emits unconditionally) it has to: an unknown tag
# falls through to its children, so a <YOUTUBE> wrapping a <URL> degrades to a
# perfectly good link, while a <TABLE> degrades to every cell in a row run
# together with no separators at all. That degraded form is exactly what a
# *natively typed* Flarum table does when the plugin is switched off -- so the
# risk isn't specific to migrated content -- but this script can see whether
# the extension is there and pick the better of the two representations, which
# a forum authoring content live cannot.
_PIPE_TABLES_AVAILABLE = False
# Set with it: fof/formatting's MediaEmbed is on, so an embed recovered from an IPS iframe is stored
# the way Flarum stores a link a member pastes on its own (the bare URL as the link's text), which an
# edit-and-save turns back into the same player. Off, the link keeps the embed's title, the better
# fallback when there's no player (rewrite_media_embeds()).
_MEDIA_EMBED_AVAILABLE = False

# Commands the operator must run *in Flarum* once the import finishes, because
# this script writes to the database and filesystem directly and so can never
# trigger the application-side invalidation a normal admin action would.
# Printed as their own section of the end-of-run report -- see
# print_diagnostic_report(). Ordered, de-duplicated.
_REQUIRED_FOLLOWUPS: list[tuple[str, str]] = []


def require_followup(command: str, why: str) -> None:
    if not any(cmd == command for cmd, _ in _REQUIRED_FOLLOWUPS):
        _REQUIRED_FOLLOWUPS.append((command, why))


def guess_emoticon_emoji(shortcode: str) -> Optional[str]:
    """Real Unicode emoji for a classic IPS emoticon shortcode, when the
    match is unambiguous -- see `_EMOTICON_EMOJI` above for what's covered
    and why. Returns None (caller falls back to the shortcode text itself,
    unchanged) for anything not confidently mapped."""
    return _EMOTICON_EMOJI.get(shortcode.strip().lower())


def _emoticon_replacement(soup: BeautifulSoup, alt: str) -> Any:
    """Single shared resolution path for every place an unresolvable classic
    IPS emoticon `<img>` gets replaced (there turn out to be three distinct
    real HTML shapes for one, not just the `data-emoticon`/`ipsEmoji`
    attribute case -- see the call sites): a real migrated custom-emoji row
    first (--with-custom-emoji), then the best-effort Unicode mapping, then
    the bare shortcode text unchanged."""
    shortcode = alt.strip()
    if _IPS_PLACEHOLDER_TEXT_RE.search(urllib_unquote(shortcode)):
        return ""
    if shortcode in _MIGRATED_EMOJI_SHORTCODES:
        placeholder = soup.new_tag("flamoji")
        placeholder.string = shortcode
        return placeholder
    return guess_emoticon_emoji(alt) or alt


# Alt text that is an address or file name rather than words: IPS uses the file name (or, for a
# proxied image whose source was lost, `imageproxy.php?img=&key=…`) as the default alt.
_ALT_ADDRESS_RE = re.compile(r"imageproxy\.php|://|\.(?:jpe?g|png|gif|webp|bmp)(?:[?#]|$)", re.IGNORECASE)


def _unavailable_image_text(soup: BeautifulSoup, img: Tag) -> Any:
    """What an image with nothing left to show becomes: `_emoticon_replacement()` (an
    emoticon's emoji, or its words), except that alt text naming the image's file or address
    is put in square brackets, so it reads as the missing image it was (IPS shows a broken
    image there) rather than as part of the sentence. Naming it: the alt looks like an address
    or file name, or it is the image's own `src`/`data-src` (IPS's default alt, e.g.
    `my%20car` for `src="my%20car"`)."""
    alt = img.get("alt", "") or ""
    replacement = _emoticon_replacement(soup, alt)
    text = alt.strip()
    if not (isinstance(replacement, str) and replacement == alt and text):
        return replacement
    sources = {str(img.get(a) or "").strip() for a in ("src", "data-src")} - {""}
    names = sources | {src.rstrip("/").rsplit("/", 1)[-1] for src in sources}
    if _ALT_ADDRESS_RE.search(text) or text in names:
        return f"[{text}]"
    return replacement


def sanitize_html(html: Optional[str]) -> str:
    """Port of Src::sanitizeHtml() — strips scripts/embeds/handlers before any
    DOM parsing happens.

    Embedded third-party content is converted to a plain link *first* (see
    rewrite_media_embeds): the iframe still never survives, but what it
    pointed at is no longer thrown away with it."""
    html = html or ""
    html = rewrite_media_embeds(html)
    for pattern in (_SCRIPT_RE, _SCRIPT_LOOSE_RE,
                    _DANGEROUS_TAG_RE, _DANGEROUS_TAG_LOOSE_RE,
                    _DANGEROUS_SELFCLOSE_RE, _DANGEROUS_SELFCLOSE_LOOSE_RE):
        html = pattern.sub("", html)
    html = _ON_ATTR_DQ_RE.sub("", html)
    html = _ON_ATTR_SQ_RE.sub("", html)
    html = _JS_HREF_RE.sub(r'\1="#"', html)
    return html.strip()


def _soup_fragment(html: str) -> BeautifulSoup:
    return BeautifulSoup(f"<div id='ips-root'>{html}</div>", BS4_PARSER)


def _clean_ips_dom(html: Optional[str]):
    """Parses `html` and applies every InvisionImporter::ipsHtml() mutation
    (mentions -> user-mention tokens, emoticon images -> alt text, IPS quote blocks ->
    plain blockquote with attribution, class/style/data-* attributes
    stripped) to the tree in place.

    Returns `(soup, root)` on success, or `(None, None)` for empty input or
    input the parser couldn't find an `#ips-root` wrapper for (very rare) —
    callers fall back to `sanitize_html(html)` as plain-ish text in that
    case. Split out from `clean_ips_html()` (which just serializes this back
    to a string) so `clean_and_render()` can go straight from cleaned DOM to
    rendered content without a second full parse — that second parse used to
    be the single largest per-post cost once the database write path was
    fixed."""
    html = (html or "").strip()
    if html == "":
        return None, None
    html = sanitize_html(html)
    soup = _soup_fragment(html)
    root = soup.find(id="ips-root")
    if root is None:
        return None, None

    # Mentions -> a user-mention token (see user_mention_placeholder()) when the
    # link names its member, plain text otherwise. (`.parent is not None` guards
    # against a mention nested inside another already-replaced element — real
    # IPS export HTML is dirty enough that this happens; find_all() snapshots
    # the tree before this loop starts mutating it.)
    for a in root.find_all("a"):
        classes = a.get("class") or []
        if (a.has_attr("data-mentionid") or "ipsMention" in classes) and a.parent is not None:
            text = a.get_text()
            member_id = intval_default(a.get("data-mentionid"), 0)
            name = text.strip().lstrip("@").strip()
            a.replace_with(user_mention_placeholder(member_id, name) if member_id > 0 and name else text)

    # Links to IPS's own pages -> a placeholder the internal-links phase resolves (see
    # IPS_BASE_URL_TOKEN). One that can't map to anything in Flarum keeps its text, not a link.
    for a in root.find_all("a", href=True):
        if a.parent is None:
            continue
        if "<fileStore." in html_unescape(a["href"]):
            token = filestore_link_placeholder(a["href"])
            if token:
                a["href"] = token
            else:
                a.unwrap()
            continue
        if _ips_site_path(a["href"]) is None:
            continue
        token = internal_link_placeholder(a["href"])
        if token:
            a["href"] = token
        else:
            a.unwrap()

    # Emoticon images -> their alt text; lazy-loaded images -> real src.
    #
    # IPS's classic lazy-load pattern points `src` at a 1x1 placeholder
    # (.../interface/js/spacer.png) and puts the real target in `data-src` —
    # this is extremely common in real exports (one real forum dump had it in
    # >20% of all posts) and `src` is never actually empty in this case, so
    # checking `not img.get("src")` alone (as the reference PHP importer
    # does) misses essentially all of them. `data-src` itself sometimes holds
    # an unresolved IPS template token like `<fileStore.core_Emoticons>/...`
    # (evaluated by IPS's own renderer at display time, never by anything
    # reading the raw DB) — typically for built-in emoticon/theme graphics
    # rather than user content, and unresolvable without that renderer, so
    # those fall back to alt text exactly like a normal emoticon rather than
    # emitting a broken link. Some real posts (found in PM composer output
    # specifically) skip the lazy-load indirection entirely and put the same
    # kind of unresolved token directly in `src` — checked for separately
    # since it isn't a placeholder-src case at all.
    for img in root.find_all("img"):
        if img.parent is None:
            continue
        classes = img.get("class") or []
        src = (img.get("src") or "").strip()
        data_src = (img.get("data-src") or "").strip()
        is_placeholder_src = src == "" or src.lower().endswith("spacer.png")
        linked = None
        if not (img.has_attr("data-emoticon") or "ipsEmoji" in classes):
            linked = _filestore_image_url(data_src if is_placeholder_src else src)
        if linked:
            img["src"] = linked
        elif img.has_attr("data-emoticon") or "ipsEmoji" in classes:
            img.replace_with(_emoticon_replacement(soup, img.get("alt", "") or ""))
        elif is_placeholder_src:
            if not data_src:
                # A placeholder src with an *empty* `data-src` -- IPS writes
                # `data-src=""` for both a real emoticon (alt=":lol:") and an
                # attachment thumbnail whose placeholder never resolved
                # (alt="", data-fileid=...). Neither has an image to point at,
                # and this used to fall through every branch and store the 1x1
                # spacer itself as a real <IMG>, i.e. a visibly broken image
                # (81 posts). Alt text is the only thing left, and resolves a
                # shortcode where there is one; an empty alt drops the image.
                img.replace_with(_unavailable_image_text(soup, img))
            elif _IPS_TEMPLATE_TOKEN_RE.match(data_src):
                # Same "unresolvable built-in emoticon/theme graphic" case as
                # the data-emoticon branch above -- just reached via IPS's
                # lazy-load indirection instead of an explicit attribute.
                # Confirmed directly against real data this is in fact the
                # *more common* of the two shapes for a real emoticon (found
                # while validating --with-custom-emoji: a real ":lol:" post
                # took exactly this branch, not the data-emoticon one) --
                # so it needs the same shortcode resolution, not just a bare
                # alt-text fallback.
                img.replace_with(_emoticon_replacement(soup, img.get("alt", "") or ""))
            else:
                img["src"] = data_src
        elif not is_placeholder_src and _IPS_TEMPLATE_TOKEN_RE.match(src):
            img.replace_with(_emoticon_replacement(soup, img.get("alt", "") or ""))

    # Whatever an image still points at must be http(s) (protocol-relative becomes https in
    # _render_inline). The rest has no image to show: IPS 3 emoticons stored with their
    # unexpanded `{SMILIES_PATH}/love.png` template path (alt `<3`), a theme's `{option}`
    # placeholder, `[img]some words[/img]`, paths relative to the old site, `data:` URIs.
    # Same fallback as an unresolvable emoticon: the alt text (shortcode resolved), or nothing
    # when the alt is itself a template placeholder (_emoticon_replacement).
    for img in root.find_all("img"):
        src = (img.get("src") or "").strip()
        if img.parent is None or _IMAGE_SRC_RE.match(src):
            continue
        if _SCHEMELESS_IMAGE_SRC_RE.match(src):
            # `www.example.org/photo.jpg` with the scheme left off: broken on the old site too
            # (relative to the topic's URL), but plainly an address.
            img["src"] = "https://" + src
            continue
        img.replace_with(_unavailable_image_text(soup, img))

    # Comments, CDATA and processing instructions are strings to bs4, and would otherwise be
    # rendered as visible text (`<!-- x -->` showed up as ` x ` in a post).
    for node in root.find_all(string=lambda s: isinstance(s, PreformattedString)):
        node.extract()

    # A line break inside a code block is a newline: get_text() at render time would drop it and
    # run the lines together.
    for pre in root.find_all("pre"):
        for br in pre.find_all("br"):
            br.replace_with("\n")

    # A list nested directly in a list (`<ul><li>a</li><ul><li>b</li></ul></ul>`, invalid but
    # what old editors wrote) displays as a sub-list of the item before it. Rendering only
    # looks at a list's <li> children, so move it into that item (or a new one) first.
    for lst in root.find_all(["ul", "ol"]):
        parent = lst.parent
        if parent is None or parent.name not in ("ul", "ol"):
            continue
        prev = lst.find_previous_sibling(True)
        if prev is not None and prev.name == "li":
            prev.append(lst.extract())
        else:
            lst.wrap(soup.new_tag("li"))

    # IPS quote blocks -> clean <blockquote> with a "user wrote:" lead-in,
    # plus -- when IPS recorded which specific post was quoted (present on
    # the large majority of real quote blocks, made when someone actually
    # clicks "Quote" on a post; absent for older/manually-typed ones) -- a
    # placeholder token embedded as plain text, resolved later once the
    # target database knows every post's real id (see
    # substitute_quote_tokens()) into a real Flarum POSTMENTION citation
    # that jumps straight to the quoted post.
    for bq in root.find_all("blockquote"):
        classes = bq.get("class") or []
        if "ipsQuote" not in classes and not bq.has_attr("data-ipsquote"):
            continue
        user = (bq.get("data-ipsquote-username") or "").strip()
        quoted_source_pid = None
        if (bq.get("data-ipsquote-contenttype") or "").strip() == "forums":
            raw_cid = (bq.get("data-ipsquote-contentcommentid") or "").strip()
            if raw_cid.isdigit():
                quoted_source_pid = int(raw_cid)
        contents_node = None
        for child in list(bq.children):
            if isinstance(child, Tag):
                child_classes = child.get("class") or []
                if "ipsQuote_citation" in child_classes:
                    child.decompose()
                    continue
                if "ipsQuote_contents" in child_classes:
                    contents_node = child
        if contents_node is not None:
            for grandchild in list(contents_node.children):
                contents_node.insert_before(grandchild.extract())
            contents_node.decompose()
        for attr in list(bq.attrs.keys()):
            del bq[attr]
        if quoted_source_pid is not None:
            # Mirrors real Flarum's own "Quote" button exactly (checked
            # directly against a native quote's stored content): there's no
            # separate "X wrote:" line at all -- the post-mention link
            # itself (rendered with its own reply icon + username) is the
            # attribution, sitting inline at the very start of the quoted
            # text's first paragraph, immediately followed by that
            # paragraph's own content. Previously this always added a
            # synthetic "X wrote:" paragraph *and* appended the mention
            # after it -- structurally unlike any real Flarum quote, and
            # since POSTMENTION carried no <s>/<e> markers at all, the
            # mention itself used to vanish entirely from the reconstructed
            # Markdown on edit (see substitute_quote_tokens()'s mode
            # parameter, which now fixes that half).
            token = quote_ref_placeholder(quoted_source_pid, user)
            # A recursive search for the first paragraph with real content,
            # not just the first <p> at any cost: real IPS quote HTML
            # doesn't always carry the ipsQuote_citation/ipsQuote_contents
            # class markers the flattening step above looks for (found
            # directly against real data -- an older/different
            # quote-rendering shape has the actual <p> nested a couple of
            # bare, unclassed <div>s deep instead, so a direct-children-only
            # search can miss it entirely), and real editors often leave a
            # genuinely empty leading <p></p> as a formatting artifact
            # (also found directly against real data) -- inserting into
            # that instead of skipping past it would leave the mention
            # sitting alone with the real quoted text starting only in the
            # *next* paragraph.
            first_p = next((p for p in bq.find_all("p") if p.get_text(strip=True)), None)
            if first_p is not None:
                # IPS's own formatting whitespace (`<p>\n\t\t\tText`) is leading -- meaningless -- until
                # the token goes in front of it; left there, it's a raw newline after the citation,
                # which an edit turns into a line break (Flarum's automatic line breaks).
                lead_text = first_p.contents[0] if first_p.contents else None
                if isinstance(lead_text, NavigableString) and lead_text != lead_text.lstrip():
                    lead_text.replace_with(NavigableString(lead_text.lstrip()))
                first_p.insert(0, NavigableString(token + " "))
            else:
                lead = soup.new_tag("p")
                lead.append(NavigableString(token))
                bq.insert(0, lead)
        elif user:
            # No resolvable source post (an older/manually-typed quote) --
            # there's no real Flarum convention to mirror here (its own
            # Quote button always produces a resolvable mention), so the
            # synthetic "X wrote:" lead-in remains the best available
            # attribution.
            cite = soup.new_tag("p")
            strong = soup.new_tag("strong")
            strong.string = f"{user} wrote:"
            cite.append(strong)
            bq.insert(0, cite)

    # Strip IPS styling hooks from every remaining element -- except the few
    # the renderer genuinely consumes, which are rewritten down to a
    # validated allow-list rather than kept as-is. Everything the renderer
    # can actually turn into a real Flarum tag has to survive this pass:
    # `color`/`font-size` (-> COLOR/SIZE, from flarum/bbcode),
    # `text-align:center` (-> CENTER), the `ipsSpoiler*` classes (-> SPOILER)
    # and a code block's `lang-*` class (-> CODE's lang attribute). The
    # values are re-validated at render time too -- this is belt and braces
    # for something that ends up inside a style attribute.
    for el in root.find_all(True):
        keep_style: list[str] = []
        css = _css_declarations(el)
        color = _css_color(css.get("color"))
        if color:
            keep_style.append(f"color:{color}")
        size_px = _css_font_size_px(css.get("font-size"))
        if size_px is not None:
            keep_style.append(f"font-size:{size_px}px")
        # Column alignment on a table cell survives too, but only where a
        # real table can carry it (see _TABLE_ALIGN_SEPARATOR) -- IPS writes
        # it as either a style or the legacy `align` attribute, and the
        # attribute would otherwise be stripped with everything else below.
        align = css.get("text-align")
        if not align and el.name in ("td", "th"):
            legacy = el.get("align")
            align = legacy.strip().lower() if isinstance(legacy, str) else None
        if align == "center" or (align in _TABLE_ALIGN_SEPARATOR and el.name in ("td", "th")):
            keep_style.append(f"text-align:{align}")
        keep_class = [c for c in (el.get("class") or [])
                      if c.startswith(("ipsSpoiler", "lang-", "language-"))]
        for attr in list(el.attrs.keys()):
            if attr in ("class", "style") or attr.startswith("data-"):
                del el[attr]
        if keep_style:
            el["style"] = ";".join(keep_style)
        if keep_class:
            el["class"] = keep_class

    return soup, root


def clean_ips_html(html: Optional[str]) -> str:
    """Port of InvisionImporter::ipsHtml() — string in, string out. Prefer
    `clean_and_render()` in any hot path that's just going to feed this
    straight into `html_to_flarum_content()` anyway (posts, signatures):
    it does the same cleaning without re-parsing the result."""
    soup, root = _clean_ips_dom(html)
    if root is None:
        stripped = (html or "").strip()
        return sanitize_html(stripped) if stripped else ""
    return "".join(str(c) for c in root.contents).strip()


# ───────────────────────────── images ─────────────────────────────────────

def _img_display_width(node: Any) -> Optional[int]:
    """IPS's display width for an image (`width="100"` on a thumbnail, `width="422"` on a
    scaled-down attachment); IPS pairs it with `height: auto`, so the width alone keeps the
    shape. None when absent or not a plain positive number."""
    if not isinstance(node, Tag):
        return None
    value = str(node.get("width") or "").strip()
    if not value.isdigit():
        return None
    width = int(value)
    return width if 0 < width <= 10000 else None


def _bbcode_attr(value: str) -> str:
    """A quoted BBCode attribute value, escaped as s9e's own parser reads it (`\\"` and `\\\\`,
    checked with test/s9e_check)."""
    return '"' + value.replace("\\", "\\\\").replace('"', '\\"') + '"'


def img_xml(src: str, alt: str = "", title: str = "", width: Optional[int] = None,
            editable: bool = False) -> str:
    """One `<IMG>`, attributes in alphabetical order (s9e's own order: Flarum's compiled renderer
    quick-renders IMG with a regex expecting it, and an attribute out of place renders empty).
    Editable content needs the source markers: the Markdown form `![alt](src "title")`, or, to
    keep a display width (which Markdown can't express), flarum/bbcode's
    `[img alt="…" title="…" width=N]src[/img]`. Both checked against the real formatter."""
    attrs = (f'alt="{html_escape(alt, quote=True)}" ' if alt else "") \
        + f'src="{html_escape(src, quote=True)}"' \
        + (f' title="{html_escape(title, quote=True)}"' if title else "") \
        + (f' width="{width}"' if width else "")
    if not editable:
        return f"<IMG {attrs}/>"
    if width:
        opener = "[img" + (f" alt={_bbcode_attr(alt)}" if alt else "") \
            + (f" title={_bbcode_attr(title)}" if title else "") + f" width={width}]"
        return f"<IMG {attrs}><s>{_esc(opener)}</s>{_esc(src)}<e>[/img]</e></IMG>"
    closer = f"]({src}" + (f' "{title}"' if title else "") + ")"
    return f"<IMG {attrs}><s>![</s>{_esc_md(alt)}<e>{_esc(closer)}</e></IMG>"


# ───────────────────────────── attachment placeholder rewriting ───────────

def attachment_placeholder(attach_id: int, width: Optional[int] = None) -> str:
    """`width`: the display width IPS gave the embedded image (a thumbnail or a scaled-down
    picture), carried through so the migrated image keeps that size."""
    return f"IPSATTACHMENTTOKEN{attach_id}" + (f"W{width}" if width else "") + "ENDTOKEN"


_ATTACHMENT_TOKEN_RE = re.compile(r"IPSATTACHMENTTOKEN(\d+)(?:W(\d+))?ENDTOKEN")


def quote_ref_placeholder(source_pid: int, username: str) -> str:
    """The quoted user's display name (as it appeared in the original
    quote, at cleaning time) is embedded directly in the token rather than
    looked up again at substitution time -- there's no reverse target-user-
    id -> username map kept anywhere else in this script, and this is the
    only piece of a POSTMENTION tag that isn't purely structural (post/
    discussion id, number). base64 (urlsafe, unpadded) keeps the token's
    own regex simple regardless of what characters a real username has."""
    b64 = base64.urlsafe_b64encode(username.encode("utf-8")).decode("ascii").rstrip("=")
    return f"IPSQUOTEREFTOKEN{source_pid}:{b64}ENDTOKEN"


_QUOTE_REF_TOKEN_RE = re.compile(r" ?IPSQUOTEREFTOKEN(\d+):([A-Za-z0-9_-]*)ENDTOKEN")


def user_mention_placeholder(member_id: int, name: str) -> str:
    """An IPS @mention (`<a data-mentionid="N">@Name</a>`), resolved by
    substitute_user_mention_tokens() into a real Flarum USERMENTION once it's
    known whether -- and as whom -- member N was migrated. The name as written
    rides along, base64'd, the same way as quote_ref_placeholder()'s."""
    b64 = base64.urlsafe_b64encode(name.encode("utf-8")).decode("ascii").rstrip("=")
    return f"IPSUSERMENTIONTOKEN{member_id}:{b64}ENDTOKEN"


_USER_MENTION_TOKEN_RE = re.compile(r"IPSUSERMENTIONTOKEN(\d+):([A-Za-z0-9_-]*)ENDTOKEN")
# What PCRE's \b/\B count as a word character in flarum/mentions' (non-/u) regexes.
_ASCII_WORD_CHAR_RE = re.compile(r"[A-Za-z0-9_]")


# IPS stores links to its own pages with a literal `<___base_url___>` template token in place of
# the site URL (`href="<___base_url___>/topic/123-slug/?do=findComment&comment=456"`), which only
# IPS's live renderer substitutes. Stored as-is it renders as a broken relative link, so the
# cleaner swaps each one it understands for internal_link_placeholder(), and the internal-links
# phase resolves those once every post exists (a link can point *forward*, unlike a quote, so this
# can't be done batch by batch the way substitute_quote_tokens() is). Checked against every shape
# in the real dataset: profile/topic/forum links, attachment.php links, and topic embeds
# (`data-embed-src=".../topic/...?do=embed&embedComment=N"`).
IPS_BASE_URL_TOKEN = "<___base_url___>"
_IPS_INTERNAL_PATH_RES = (
    ("topic", re.compile(r"^(?:index\.php\?/?)?topic/(\d+)(?:[-/?#]|$)")),
    ("forum", re.compile(r"^(?:index\.php\?/?)?forum/(\d+)(?:[-/?#]|$)")),
    ("profile", re.compile(r"^(?:index\.php\?/?)?profile/(\d+)(?:[-/?#]|$)")),
    ("attachment", re.compile(r"^applications/core/interface/file/attachment\.php\?(?:.*&)?id=(\d+)")),
    # A topic tag's listing (`tags/forums/FS/`, or `tags/FS/`); the name rides in the token base64'd.
    ("tag", re.compile(r"^(?:index\.php\?/?)?tags/(?:forums/)?([^/?#]+)")),
    # A search for one tag (`search/?tags=FS/`, as a forum's rules link its prefixes): that tag's
    # listing too. A multi-tag search (comma-separated) names no single tag, so it stays text.
    ("tag", re.compile(r"^(?:index\.php\?/?)?search/?[?&](?:[^#]*&)?tags=([^&#/,]+)/?(?:[&#]|$)")),
)
# The specific post a topic link points at: ?do=findComment&comment=N, #findComment-N,
# #comment-N, or an embed's embedComment=N.
_IPS_COMMENT_ID_RE = re.compile(r"(?:[?&](?:comment|embedComment)=|#(?:findComment|comment)-)(\d+)")


# --ips-url: the old forum's own address. IPS keeps it only in conf_global.php (`board_url`), not
# the database, so it has to be given; it defaults to --base-url, as a production run puts Flarum at
# the old forum's address. With it, absolute links members pasted to the old forum
# (`https://old.example/topic/123-...`, protocol-relative, with or without `www.`) are treated
# exactly like IPS's own `<___base_url___>` ones. Set from main() via set_ips_site_url().
_IPS_SITE_URL_RE: Optional[re.Pattern] = None
# An address inside the old forum's uploads/ folder (group 1: the path under it, still URL-encoded),
# for the linked-uploads phase. Stops at a quote, bracket or space, so it ends where an XML attribute
# or the `](…)` of rich-editable markup does.
_IPS_UPLOADS_URL_RE: Optional[re.Pattern] = None
# The old forum's address as written into a post by _filestore_image_url(), and the --uploads-root it
# checks files against: both set only when the linked-uploads phase will run (set_linked_uploads_root()).
_IPS_SITE_BASE: Optional[str] = None
_LINKED_UPLOADS_ROOT: Optional[str] = None


def set_linked_uploads_root(uploads_root_real: Optional[str]) -> None:
    global _LINKED_UPLOADS_ROOT
    _LINKED_UPLOADS_ROOT = uploads_root_real


def set_ips_site_url(url: Optional[str]) -> None:
    global _IPS_SITE_URL_RE, _IPS_UPLOADS_URL_RE, _IPS_SITE_BASE
    if not url:
        _IPS_SITE_URL_RE = _IPS_UPLOADS_URL_RE = _IPS_SITE_BASE = None
        return
    m = re.match(r"^(?:https?:)?//(?:www\.)?([^/?#]+)(/[^?#]*)?$", url.strip(), re.I)
    if not m:
        die(f"--ips-url must be the old forum's address, like https://forum.example (got '{url}').")
    prefix = (m.group(2) or "").rstrip("/")
    _IPS_SITE_BASE = f"https://{m.group(1)}{prefix}"
    _IPS_SITE_URL_RE = re.compile(r"^(?:https?:)?//(?:www\.)?" + re.escape(m.group(1)) + re.escape(prefix)
                                  + r"(?=[/?#]|$)", re.I)
    # Not inside another address (web.archive.org/web/2015/http://..., ?url=http://...).
    _IPS_UPLOADS_URL_RE = re.compile(r"(?<![\w/.:%=-])(?:https?:)?//(?:www\.)?" + re.escape(m.group(1)) + re.escape(prefix)
                                     + r"/uploads/([^\"'<>\s()?#]+)(?:\?[^\"'<>\s()#]*)?(?:#[^\"'<>\s()]*)?",
                                     re.I)


def _ips_site_path(url: Optional[str]) -> Optional[str]:
    """A link to the old forum itself, as a path relative to its root; None for any other link."""
    url = html_unescape(url or "").strip()
    if url.startswith(IPS_BASE_URL_TOKEN):
        return url[len(IPS_BASE_URL_TOKEN):].lstrip("/")
    m = _IPS_SITE_URL_RE.match(url) if _IPS_SITE_URL_RE else None
    return url[m.end():].lstrip("/") if m else None


def internal_link_placeholder(url: str) -> Optional[str]:
    """The placeholder token for an IPS-internal URL, or None if `url` isn't one this script can
    point anywhere useful (settings, search, discover, ...)."""
    path = _ips_site_path(url)
    if path is None:
        return None
    for kind, pattern in _IPS_INTERNAL_PATH_RES:
        m = pattern.match(path)
        if m:
            if kind == "tag":
                name = urllib_unquote(m.group(1)).strip()
                ref = base64.urlsafe_b64encode(name.encode("utf-8")).decode("ascii").rstrip("=")
                return f"IPSLINKTOKEN{kind}:{ref}:0ENDTOKEN" if name else None
            sub = _IPS_COMMENT_ID_RE.search(path) if kind == "topic" else None
            return f"IPSLINKTOKEN{kind}:{m.group(1)}:{sub.group(1) if sub else 0}ENDTOKEN"
    return None


_INTERNAL_LINK_TOKEN_RE = re.compile(
    r"IPSLINKTOKEN(topic|forum|profile|attachment|tag|attachfile):([A-Za-z0-9_-]+):(\d+)ENDTOKEN")

# IPS's storage placeholder for an attachment file, `<fileStore.core_Attachment>/monthly_05_2013/x.jpg`.
# rewrite_attachment_placeholders() resolves the ones belonging to the post itself; a link to
# another post's attachment (old IPS 3 thumbnail-to-full links, mostly) is left for the
# internal-links phase, by path (`attachfile`). Any other <fileStore.*> link has nowhere to go.
_IPS_FILESTORE_ATTACHMENT = "<fileStore.core_Attachment>/"


def filestore_link_placeholder(url: str) -> Optional[str]:
    url = html_unescape(url or "").strip()
    if not url.startswith(_IPS_FILESTORE_ATTACHMENT):
        return None
    path = url[len(_IPS_FILESTORE_ATTACHMENT):].split("?", 1)[0].split("#", 1)[0]
    ref = base64.urlsafe_b64encode(path.encode("utf-8")).decode("ascii").rstrip("=")
    return f"IPSLINKTOKENattachfile:{ref}:0ENDTOKEN" if path else None


def _filestore_image_url(value: str) -> Optional[str]:
    """For the linked-uploads phase: an image that names an attachment file by its storage path
    (`<fileStore.core_Attachment>/monthly_05_2013/x.jpg`) but isn't one of the post's own
    attachments, as the old forum's own uploads/ address, which migrate_linked_uploads() then
    copies and rewrites. IPS stores a picture pasted from another post this way (with that post's
    `data-fileid`), as did its IPS 3 upgrade for thumbnails whose attachment row is gone, and shows
    the file from the path either way. None when the file isn't in --uploads-root (the image then
    falls back to its alt text), or when that phase won't run (--skip-linked-uploads, no --uploads-root or
    --public-path, --ips-url '')."""
    if not _LINKED_UPLOADS_ROOT or not _IPS_SITE_BASE:
        return None
    value = html_unescape(value or "").strip()
    if not value.startswith(_IPS_FILESTORE_ATTACHMENT):
        return None
    path = value[len(_IPS_FILESTORE_ATTACHMENT):].split("?", 1)[0].split("#", 1)[0]
    path = urllib_unquote(path)
    try:
        source_asset_path(_LINKED_UPLOADS_ROOT, path)
    except IpsAssetUnavailable:
        return None
    # Percent-encoded: real names carry brackets and spaces (`photo(1).png`), which would end the
    # address early in the `](…)` of rich-editable markup and in _IPS_UPLOADS_URL_RE.
    return f"{_IPS_SITE_BASE}/uploads/{urllib_quote(path, safe='/')}"


def _contains_stored_path(value: str, paths: list[str]) -> bool:
    from urllib.parse import unquote
    decoded = unquote(value or "")
    return any(p and p in decoded for p in paths)


def rewrite_attachment_placeholders(html: str, attachments: dict[int, dict]) -> tuple[str, set[int]]:
    """Port of IpsAssets::rewriteHtml(): replace inline `data-fileid` embeds
    (and, failing that, any <a>/<img> whose href/src matches an attachment's
    stored path) with a plain-text placeholder token, so later processing
    (markdown/content conversion) can't mangle the reference."""
    if not html or not attachments:
        return html, set()
    soup = _soup_fragment(html)
    root = soup.find(id="ips-root")
    if root is None:
        return html, set()

    # Real IPS export HTML nests attachment markup (e.g. an <a data-fileid>
    # wrapping an <img data-fileid>) often enough that replacing the outer
    # element mid-loop detaches the inner one before find_all()'s pre-loop
    # snapshot gets to it — `.parent is None` is that "already removed by an
    # earlier iteration" check, on both the matched element and whichever of
    # it/its <a> wrapper we're about to replace.
    used: set[int] = set()
    for el in root.find_all(True):
        if el.parent is None or not el.has_attr("data-fileid"):
            continue
        try:
            attach_id = int(el["data-fileid"])
        except ValueError:
            continue
        if attach_id not in attachments:
            continue
        replace_target = el
        if el.parent is not None and isinstance(el.parent, Tag) and el.parent.name == "a":
            replace_target = el.parent
        if replace_target.parent is None:
            continue
        image = el if el.name == "img" else el.find("img")
        replace_target.replace_with(attachment_placeholder(attach_id, _img_display_width(image)))
        used.add(attach_id)

    for attach_id, attachment in attachments.items():
        if attach_id in used:
            continue
        paths = [p for p in [attachment.get("attach_location") or "",
                              attachment.get("attach_thumb_location") or ""] if p]
        found = False
        for anchor in root.find_all("a"):
            if anchor.parent is not None and _contains_stored_path(anchor.get("href", ""), paths):
                anchor.replace_with(attachment_placeholder(attach_id))
                used.add(attach_id)
                found = True
                break
        if found:
            continue
        for image in root.find_all("img"):
            if image.parent is not None and _contains_stored_path(image.get("src", ""), paths):
                image.replace_with(attachment_placeholder(attach_id, _img_display_width(image)))
                used.add(attach_id)
                break

    return "".join(str(c) for c in root.contents), used


# ───────────────────────── HTML -> best-effort Flarum content XML ─────────
#
# Flarum stores post/signature bodies pre-parsed, as XML produced by its
# s9e/text-formatter configuration (roughly `<t><p>text</p></t>` with tags
# such as <B>/<I>/<S>/<URL url="">/<QUOTE>/<LIST>/<LI>/<CODE>/<C> for rich
# formatting). That formatter only exists inside a booted Flarum app, so this
# renders a best-effort approximation directly from the cleaned IPS DOM. See
# README.md's "Known limitations" for caveats,
# and --content-mode=plain for a guaranteed-safe fallback.

ZERO_WIDTH_SPACE = "​"
# Verified against the real formatter: Flarum's bundled `flarum/markdown`
# extension configures s9e/text-formatter's stock Litedown plugin
# (`$config->Litedown` in extensions/markdown/extend.php) with no tag
# renames, so these are the *actual* shipped tag names/templates
# (s9e/TextFormatter src/Plugins/Litedown/Configurator.php), not a guess —
# cross-checked against that plugin's own test fixtures (e.g.
# tests/Plugins/Litedown/Parser/Passes/EmphasisTest.php literally asserts
# `<STRONG>`/`<EM>` output). There is no native underline tag (Markdown has
# no underline syntax), so `<u>` just unwraps to plain text.
_INLINE_TAG_MAP = {
    "b": "STRONG", "strong": "STRONG", "i": "EM", "em": "EM",
    "s": "DEL", "strike": "DEL", "del": "DEL",
    # SUB/SUP are real Litedown tags (`~sub~` / `^sup^`) -- they have their
    # own parser passes (Subscript.php/Superscript.php) and templates, and
    # were previously unwrapped to plain text here, silently losing the
    # formatting on 63 real posts.
    "sub": "SUB", "sup": "SUP",
    # U has no Markdown syntax, but it *is* a real tag: flarum/bbcode is a
    # bundled, default-enabled extension (confirmed in
    # EnableBundledExtensions::EXTENSION_WHITELIST on 1.8.19, 2.0.0-rc.8 and
    # 2.0.1) and its Configure.php adds the U BBCode from s9e's own
    # repository. 488 real posts use <u>.
    "u": "U",
}
_BLOCK_TAGS = {
    "p", "div", "blockquote", "ul", "ol", "li", "pre", "h1", "h2", "h3", "h4", "h5", "h6",
    "table", "tr", "td", "th", "tbody", "thead", "hr", "figure", "figcaption",
}
# Litedown's real Markdown delimiter for each inline tag this renderer emits
# (verified against s9e/TextFormatter's own Emphasis.php/Strikethrough.php) --
# used only in `--content-mode rich-editable` to synthesize the `<s>`/`<e>`
# markers the real parser wraps around every tag, so a migrated post can
# still be re-edited through Flarum's Markdown-reconstruction flow. Not used
# in plain "rich" mode.
#
# (opening delimiter, closing delimiter) -- the same string for Markdown's
# symmetric ones, a real pair for the BBCode-backed tags. Every entry here
# was confirmed by running the real s9e/TextFormatter 2.13.0 parser under
# Flarum's own configuration (Litedown + flarum/bbcode's exact tag list) and
# reading back the XML it produced -- see `test/s9e_ground_truth.md`.
_INLINE_TAG_DELIM = {
    "STRONG": ("**", "**"),
    "EM": ("*", "*"),
    "DEL": ("~~", "~~"),
    "SUB": ("~", "~"),
    "SUP": ("^", "^"),
    "U": ("[u]", "[/u]"),
}
_BACKTICK_RUN_RE = re.compile(r"`+")

# ── inline CSS carried across as real tags ────────────────────────────────
#
# flarum/bbcode is bundled and default-enabled (checked against
# EnableBundledExtensions::EXTENSION_WHITELIST on 1.8.19, 2.0.0-rc.8 and
# 2.0.1), and its Configure.php adds COLOR, SIZE and CENTER from
# s9e's own BBCode repository -- so an IPS `<span style="color:#16a085">`
# has a genuine destination (`<COLOR color="#16a085">`, rendering as
# `<span style="color:#16a085">`), rather than having to be flattened to
# plain text. Confirmed by running the real parser and by rendering
# hand-built XML through the real renderer.
#
# **These values are validated, not passed through.** The `#color`/`#uint`
# filters that would normally sanitize them run at *parse* time, and this
# script writes XML directly -- so an unvalidated value would land straight
# inside `style="color:{@color}"` in the render template. Since a source forum may have been
# compromised at some point, anything not matching
# these patterns is dropped rather than guessed at.
_CSS_COLOR_RE = re.compile(
    r"^(?:#[0-9a-fA-F]{3,8}"
    r"|rgba?\(\s*\d{1,3}\s*,\s*\d{1,3}\s*,\s*\d{1,3}\s*(?:,\s*(?:0|1|0?\.\d+)\s*)?\)"
    r"|[a-zA-Z]{3,20})$"
)
_CSS_DECL_RE = re.compile(r"([a-zA-Z-]+)\s*:\s*([^;]+)")
_CSS_SIZE_RE = re.compile(r"^(\d+(?:\.\d+)?)\s*(px|pt)?$")


def _strip_important(value: str) -> str:
    """`str.rstrip("!important")` would strip *characters*, not the suffix --
    turning `center` into `cente`. Real data does carry `left !important`."""
    v = value.strip()
    lowered = v.lower()
    if lowered.endswith("!important"):
        v = v[: -len("!important")].rstrip()
    return v


def _css_declarations(node: Tag) -> dict[str, str]:
    style = node.get("style") or ""
    if not isinstance(style, str) or ":" not in style:
        return {}
    return {k.strip().lower(): _strip_important(v).lower()
            for k, v in _CSS_DECL_RE.findall(style)}


def _css_color(value: Optional[str]) -> Optional[str]:
    value = (value or "").strip()
    if not value or value in ("inherit", "initial", "unset", "transparent", "currentcolor"):
        return None
    return value if _CSS_COLOR_RE.match(value) else None


def _css_font_size_px(value: Optional[str]) -> Optional[int]:
    """Real data carries `14px`, `12.8px`, `10pt` and keywords like `medium`
    (surveyed directly across the validated dataset). Only absolute px/pt
    map onto SIZE's px-valued template; keywords and relative units
    (em/rem/%/larger) have no fixed px equivalent and are dropped."""
    m = _CSS_SIZE_RE.match((value or "").strip())
    if not m:
        return None
    number = float(m.group(1))
    if (m.group(2) or "px") == "pt":
        number *= 4.0 / 3.0          # CSS's own fixed 1pt = 1.333px
    px = int(round(number))
    return px if 1 <= px <= 200 else None


def _esc(text: str) -> str:
    return html_escape(text or "", quote=False)


# Litedown's own escapable-punctuation set (verified against
# ParsedText.php's constructor, which hides a backslash-escaped one of
# these from every other parsing pass) -- used by _esc_md() below to
# protect IMG's alt-text-as-content specifically. Not used anywhere else:
# every other wrapped tag's content (STRONG/EM/DEL/URL/C) *is* the visible
# rendered text (confirmed against Rendering.php: `s`/`e`/`i` tags always
# render as nothing, tag-agnostic, but the real content sitting *outside*
# them, between the tags, does not), so backslash-escaping it would show
# literal backslashes on an already-correctly-displaying post -- a real,
# unresolved limitation of this synthesis, but not one unique to it:
# ParsedText::decode() discards the same backslash-escape information for
# genuinely hand-typed Flarum content too, so a native post's own
# escaped-literal characters aren't safe from this either on next edit.
# (Correction, 2026-10-24: that's true of a *bare* backslash only. Flarum core
# enables s9e's Escaper plugin, whose stored form `<ESC><s>\</s>*</ESC>` renders
# the bare character and unparses to `\*` -- so visible text could be protected
# that way; _escape_literal_markdown() does.)
_MD_ESCAPE_RE = re.compile(r"([!\"'()*\[\\\]^_`~])")


def _esc_md(text: str) -> str:
    """`_esc()` plus Markdown-escaping, for text that lands somewhere the
    real renderer never displays but Unparser::unparse() (strip_tags +
    html_entity_decode) still exposes to a fresh Markdown parse on the next
    edit-save. Safe only where display genuinely never looks at the text:
    verified against Images.php + Configurator.php that IMG's real render
    template is attribute-only (`<img src="{@src}"><xsl:copy-of
    select="@alt"/>...`, no `<xsl:apply-templates/>` at all) -- alt text
    doubling as IMG's wrapped content in rich-editable mode is invisible to
    display either way, so escaping it here is a pure win, not a tradeoff.
    """
    return _MD_ESCAPE_RE.sub(r"\\\1", _esc(text))


# Literal text that a fresh Markdown parse would turn into formatting on the next edit-save
# (`*cough*`, `~4.50`, `x^2`, `||`, a line starting `- ` or `> `). Ground truth from test/s9e_check:
# Flarum's Escaper stores `\X` as `<ESC><s>\</s>X</ESC>`, which renders as the bare X. Placeholder
# tokens (resolved later), bare URLs and entities other than `&gt;` pass through untouched; an
# underscore inside a word is inert, so it stays bare.
_LITERAL_MD_INLINE_RE = re.compile(
    r"(IPS[A-Z]+TOKEN.*?ENDTOKEN|(?:https?|ftp)://[^\s<]+|www\.[^\s<]+|&(?!gt;)[#\w]+;)"
    r"|(&gt;(?=!)|[\\*`~^\[\]|]|(?<!\w)_|_(?!\w))")
# At the start of a line: a quote, list item, heading, numbered item or horizontal rule.
_LITERAL_MD_LINE_START_RE = re.compile(
    r"^([ \t]*)(?:(&gt;)|([-+#])(?=[\s#-]|$)|(\d+)(\.)(?=\s|$))")
# Tags whose text isn't literal Markdown: markers, code, emoji, IMG's escaped alt, mentions.
_LITERAL_MD_SKIP_TAGS = {"s", "e", "i", "C", "CODE", "E", "ESC", "HR", "IMG", "USERMENTION", "POSTMENTION"}
_XML_PIECE_RE = re.compile(r"<[^>]*>|[^<]+")
# A block marker's own text (`> `, `- `, `1. `): what follows it still begins the line.
_BLOCK_MARKER_TEXT_RE = re.compile(r"(?:&gt;!?|[-+*]|\d+\.|\s)*")


def _md_esc(char: str) -> str:
    return f"<ESC><s>\\</s>{char}</ESC>"


def _escape_literal_markdown(body: str) -> str:
    """Rich-editable mode: wrap literal Markdown syntax characters in visible text in `<ESC>`, so
    the post shows the same and an unchanged edit-save keeps them literal. (`===` under a line
    would still make a heading: `=` isn't escapable.)"""
    out: list[str] = []
    stack: list[str] = []
    line_start = True

    def escape_line(line: str, at_start: bool) -> str:
        m = _LITERAL_MD_LINE_START_RE.match(line) if at_start else None
        if m:
            lead, quote, marker, digits, dot = m.groups()
            head = lead + (digits + _md_esc(dot) if digits else _md_esc(quote or marker))
            return head + escape_line(line[m.end():], False)
        return _LITERAL_MD_INLINE_RE.sub(lambda m: m.group(1) or _md_esc(m.group(2)), line)

    for piece in _XML_PIECE_RE.findall(body):
        if piece.startswith("<"):
            out.append(piece)
            name = re.match(r"</?([A-Za-z0-9]+)", piece)
            if name and not piece.endswith("/>"):
                if piece.startswith("</"):
                    if name.group(1) in stack:
                        del stack[len(stack) - 1 - stack[::-1].index(name.group(1)):]
                else:
                    stack.append(name.group(1))
            continue
        lines = piece.split("\n")
        if _LITERAL_MD_SKIP_TAGS.intersection(stack):
            out.append(piece)
            if stack[-1] in ("s", "i"):
                line_start = ((len(lines) > 1 or line_start)
                              and bool(_BLOCK_MARKER_TEXT_RE.fullmatch(lines[-1])))
            else:
                line_start = len(lines) > 1 and lines[-1].strip() == ""
            continue
        out.append("\n".join(escape_line(line, line_start or i > 0) for i, line in enumerate(lines)))
        line_start = (len(lines) > 1 or line_start) and lines[-1].strip() == ""
    return "".join(out)


def _render_body(children: Any, editable: bool) -> str:
    body = _render_block_children(children, editable)
    return _escape_literal_markdown(body) if editable else body


def _code_span_delimiter(text: str) -> tuple[str, str, str]:
    """Backtick-collision-safe inline-code delimiter for rich-editable mode.

    Litedown fences a code span with a run of backticks one longer than the
    longest backtick run already inside the content (CommonMark's inline-code
    rule), and pads with a single space on each side if the content itself
    starts/ends with a backtick so the delimiter doesn't visually merge with
    it. Returns (delimiter, left_pad, right_pad).
    """
    longest = max((len(m) for m in _BACKTICK_RUN_RE.findall(text)), default=0)
    delim = "`" * (longest + 1)
    left_pad = " " if text.startswith("`") else ""
    right_pad = " " if text.endswith("`") else ""
    return delim, left_pad, right_pad


def _fence_delimiter(text: str) -> str:
    """Backtick fence for a synthesized multi-line code block in
    rich-editable mode (verified against s9e/TextFormatter's Blocks.php,
    which stores a fenced block's opening/closing fence text verbatim as
    `<s>`/`<e>` content, e.g. ```` <CODE><s>```</s>code<e>```</e></CODE> ````
    -- unlike an *indented* code block, which the same parser gives no
    markers at all, since there's no literal delimiter text to preserve
    there). Always modeled as fenced here (never indented), since that's
    the only one of the two real conventions with anything to reconstruct.

    CommonMark's fence needs at least 3 backticks, longer if the content
    itself contains a run that long (else that run would prematurely close
    the fence when re-parsed) -- same collision-avoidance idea as
    `_code_span_delimiter`, just with an unconditional floor of 3 instead
    of 1.
    """
    longest = max((len(m) for m in _BACKTICK_RUN_RE.findall(text)), default=0)
    return "`" * max(longest + 1, 3)


# Source HTML routinely indents the line after a <br> (IPS's own editor
# pretty-prints its markup). That indentation is invisible in HTML, but a
# line starting with four spaces or a tab is an *indented code block* in
# Markdown -- so leaving it in place turned the rest of the paragraph into a
# code block the moment someone opened a migrated post in the editor and
# saved it. Verified against the real parser, which is what caught it.
_AFTER_BREAK_INDENT_RE = re.compile(r"(<br/>\n)\s+")
_LINE_INDENT_RE = re.compile(r"\n[ \t]+")


def _render_inline_children(node: Tag, editable: bool = False) -> str:
    joined = "".join(_render_inline(c, editable) for c in node.children)
    joined = _AFTER_BREAK_INDENT_RE.sub(r"\1", joined)
    return _LINE_INDENT_RE.sub("\n", joined)


# Litedown's subscript/superscript syntax is far narrower than it looks
# (AbstractScript.php's two regexes, read directly): the short form `~x~`
# only accepts a run with no whitespace and no punctuation at all, and the
# long form `~(x)` accepts anything except parentheses -- but neither can
# contain nested markup, because the parser has already blanked those
# regions out by the time this pass runs. So a `<sub>` wrapping a `<strong>`
# has *no* Markdown spelling. Emitting `~` around it anyway (the obvious
# first implementation) doesn't degrade gracefully -- it leaves literal
# tildes in the text when the post is edited. Where there's no faithful
# delimiter, the tag is emitted bare instead: it still renders correctly,
# and an edit drops the tag rather than corrupting the words around it.
_SCRIPT_SHORT_SAFE_RE = re.compile(r"^[^\s!\"#$%&'()*+,\-./:;<=>?@\[\]^_`{}|~]+$")


def _script_delimiters(tag: str, inner: str) -> Optional[tuple[str, str]]:
    char = "~" if tag == "SUB" else "^"
    if "<" in inner or "&" in inner:
        return None
    if _SCRIPT_SHORT_SAFE_RE.match(inner):
        return char, char
    if "(" not in inner and ")" not in inner:
        return f"{char}(", ")"
    return None


# What a link may point at: http(s), protocol-relative, mailto:, or this script's own internal-link
# placeholder (resolved to http(s) later). Anything else -- `#`, `tel:`, a template's `{option}`, a
# path relative to the old site -- keeps its text without the link: emitted links are http(s) only.
_LINKABLE_HREF_RE = re.compile(r"^(?:(?:https?:)?//|mailto:|IPSLINKTOKEN)", re.IGNORECASE)
# Old IPS 3 BBCode links stored with their quote marks inside the href (`%22http://x%22`): broken
# on the old site too, but the real URL is right there.
_QUOTED_HREF_RE = re.compile(r'^(?:%22|")+((?:https?:)?//.*?)(?:%22|")*$', re.IGNORECASE)


def _repair_href(href: str) -> str:
    m = _QUOTED_HREF_RE.match(href)
    href = m.group(1) if m else href
    # Protocol-relative (`//host/...`): IPS writes its own URLs this way, and old pasted HTML can
    # carry one. It took the page's scheme on the old site; stored links say https outright.
    return "https:" + href if href.startswith("//") else href


def _render_inline(node: Any, editable: bool = False) -> str:
    if isinstance(node, PreformattedString):
        return ""
    if isinstance(node, NavigableString):
        return _esc(str(node))
    if not isinstance(node, Tag):
        return ""
    name = node.name.lower()
    if name in _INLINE_TAG_MAP:
        inner = _render_inline_children(node, editable)
        if not inner:
            return ""
        tag = _INLINE_TAG_MAP[name]
        if editable:
            delims = (_script_delimiters(tag, inner) if tag in ("SUB", "SUP")
                      else _INLINE_TAG_DELIM[tag])
            if delims:
                opener, closer = delims
                # Markdown can't open emphasis before a space or close it after one (`*can *` is
                # literal), so whitespace at the edges goes outside the delimiters, where it looks
                # the same; formatting around nothing but whitespace is just the whitespace.
                lead, core, trail = re.match(r"^(\s*)(.*?)(\s*)$", inner, re.S).groups()
                if not core:
                    return inner
                # Underline and strikethrough draw a line under or through that whitespace, so
                # moving it out shows. Their BBCode forms hold it (from the parser: `[u] a [/u]` ->
                # `<U><s>[u]</s> a <e>[/u]</e></U>`, `[del] a [/del]` the same as DEL), so they keep it.
                if (lead or trail) and tag in ("U", "DEL"):
                    opener, closer = ("[u]", "[/u]") if tag == "U" else ("[del]", "[/del]")
                    return f"<{tag}><s>{opener}</s>{inner}<e>{closer}</e></{tag}>"
                return f"{lead}<{tag}><s>{opener}</s>{core}<e>{closer}</e></{tag}>{trail}"
        return f"<{tag}>{inner}</{tag}>"
    if name == "a":
        href = _repair_href((node.get("href") or "").strip())
        inner = _render_inline_children(node, editable) or _esc(href)
        if not _LINKABLE_HREF_RE.match(href):
            return inner
        url_attr = f'<URL url="{html_escape(href, quote=True)}">'
        if editable and inner != _esc(href):
            closer = _esc(f"]({href})")
            link = f"{url_attr}<s>[</s>{inner}<e>{closer}</e></URL>"
        else:
            link = f"{url_attr}{inner}</URL>"
        # An embed recovered from an IPS <iframe> (see rewrite_media_embeds)
        # whose provider and media id are known: wrap the link in the real
        # s9e MediaEmbed tag. Verified by running both configurations: with
        # fof/formatting's MediaEmbed plugin enabled this renders as a proper
        # embedded player and the nested link is ignored (the provider
        # templates are attribute-only, no xsl:apply-templates); with it
        # disabled -- or the extension absent entirely -- the unknown tag
        # falls through to its children and the link renders exactly as it
        # would have anyway. So this is a free upgrade rather than a
        # dependency, and needs no flag.
        provider = (node.get("embed-provider") or "").strip().lower()
        media_id = (node.get("embed-id") or "").strip()
        tag_name = _EMBED_PROVIDER_TAGS.get(provider)
        if tag_name and media_id:
            return f'<{tag_name} id="{html_escape(media_id, quote=True)}">{link}</{tag_name}>'
        media = media_embed_tag(href) if provider in _MEDIA_EMBED_SITES else None
        if media and media[0] == provider.upper():
            attrs = "".join(f' {k}="{html_escape(v, quote=True)}"' for k, v in sorted(media[1].items()))
            return f"<{media[0]}{attrs}>{link}</{media[0]}>"
        return link
    if name == "img":
        src = (node.get("src") or "").strip()
        alt = (node.get("alt") or "").strip()
        if not _IMAGE_SRC_RE.match(src):
            return _esc(alt)
        if src.startswith("//"):
            src = "https:" + src
        elif _UPGRADE_HTTP_IMAGES and src[:7].lower() == "http://":
            src = "https://" + src[7:]
        title = (node.get("title") or "").strip()
        return img_xml(src, alt, title, _img_display_width(node), editable)
    if name == "br":
        # A forced line break is a real `<br/>` element in the stored XML,
        # not a bare newline -- confirmed by running the real parser
        # (`first line  \nsecond line` -> `<p>first line  <br/>\nsecond
        # line</p>`) and by s9e's Renderer.php, which passes `<br/>` through
        # to HTML verbatim (it literally str_replaces `<br/>` for `<br>`).
        # Emitting only "\n" -- what this did before -- put a newline inside
        # a <p>, which HTML collapses to a single space: the line break
        # simply vanished on display. 9,313 posts in the validated dataset
        # contain a <br>. Markdown's source form for it is two trailing
        # spaces before the newline, hence the padding in editable mode.
        return "  <br/>\n" if editable else "<br/>\n"
    if name == "flamoji":
        # See _clean_ips_dom()'s emoticon branch + _MIGRATED_EMOJI_SHORTCODES:
        # a real custom-emoji row exists for this exact shortcode, so emit
        # the real tag flarum-flamoji + s9e/TextFormatter's own Emoticons
        # plugin expect (verified against ParserTest.php: `<E>:)</E>`, no
        # <s>/<e> needed -- the plain text content already round-trips).
        # Unaffected by `mode`/`editable`: this isn't part of the
        # rich-editable inline-tag work, it round-trips in every mode.
        return f"<E>{_esc(node.get_text())}</E>"
    if name == "code":
        text = node.get_text()
        if editable:
            delim, lpad, rpad = _code_span_delimiter(text)
            return f"<C><s>{delim}</s>{lpad}{_esc(text)}{rpad}<e>{delim}</e></C>"
        return f"<C>{_esc(text)}</C>"
    if name in ("span", "font"):
        # Carry colour/size across as the real COLOR/SIZE tags flarum/bbcode
        # provides. font-family is deliberately not carried: Flarum's
        # bbcode extension does *not* add the FONT BBCode (checked its
        # Configure.php directly on 1.8.19, 2.0.0-rc.8 and 2.0.1), so there is
        # no tag to put it in.
        css = _css_declarations(node)
        color = _css_color(css.get("color")) or _css_color(node.get("color"))
        size_px = _css_font_size_px(css.get("font-size"))
        inner = _render_inline_children(node, editable)
        if not inner.strip():
            return inner
        if size_px is not None:
            if editable:
                inner = (f'<SIZE size="{size_px}"><s>[size={size_px}]</s>{inner}'
                         f"<e>[/size]</e></SIZE>")
            else:
                inner = f'<SIZE size="{size_px}">{inner}</SIZE>'
        if color is not None:
            attr = html_escape(color, quote=True)
            if editable:
                inner = (f'<COLOR color="{attr}"><s>[color={_esc(color)}]</s>{inner}'
                         f"<e>[/color]</e></COLOR>")
            else:
                inner = f'<COLOR color="{attr}">{inner}</COLOR>'
        return inner
    # small/mark/abbr and anything else inline-ish: unwrap.
    return _render_inline_children(node, editable)


def _render_block_children(nodes: Iterable[Any], editable: bool = False) -> str:
    out: list[str] = []
    buffer: list[str] = []

    def flush() -> None:
        text = "".join(buffer).strip()
        buffer.clear()
        if text:
            out.append(f"<p>{text}</p>")

    for node in nodes:
        if isinstance(node, PreformattedString):
            continue
        if isinstance(node, NavigableString):
            if str(node).strip() == "":
                continue
            buffer.append(_esc(str(node)))
            continue
        if not isinstance(node, Tag):
            continue
        if node.name.lower() in _BLOCK_TAGS:
            flush()
            rendered = _render_block(node, editable)
            if rendered:
                out.append(rendered)
        else:
            buffer.append(_render_inline(node, editable))
    flush()
    # Verified against s9e/TextFormatter's own BlocksTest.php: real Litedown
    # output stores a literal blank line ("\n\n") of raw text between
    # sibling block-level elements at the same nesting level (e.g.
    # "<p>foo</p>\n\n<p>bar</p>", not "<p>foo</p><p>bar</p>") -- it's how
    # Flarum's "edit this post" flow knows where one paragraph ends and the
    # next begins when reconstructing Markdown. Joining with "" instead (the
    # bug here before this fix) silently ran every paragraph in a
    # multi-paragraph post together into one line on edit, regardless of
    # --content-mode -- not something the rich-editable inline-tag markers
    # alone could ever fix, since it's about paragraph structure, not tag
    # delimiters.
    return "\n\n".join(out)


def _line_prefixed(body: str, marker: str) -> str:
    """Prefix every line of an already-rendered block body with a Markdown
    block marker, as `<i>` (ignored-text) nodes -- the shape real Litedown
    produces for blockquotes and spoilers, confirmed by running the parser:

        <QUOTE><i>&gt; </i><p>para one</p>
        <i>&gt;</i>
        <i>&gt; </i><p>para two</p></QUOTE>

    Non-empty lines get "<marker> ", blank separator lines get the bare
    marker. `<i>` has an empty render template (same as `<s>`/`<e>`), so
    this is invisible on display and only affects what Unparser gives back
    -- which is the whole point: without it, editing a migrated post
    silently dissolved every quote in it into ordinary paragraphs."""
    esc = _esc(marker)
    return "\n".join(f"<i>{esc} </i>{line}" if line else f"<i>{esc}</i>"
                     for line in body.split("\n"))


def _render_list_item(node: Tag, editable: bool, number: Optional[int]) -> str:
    """One `<LI>`. In editable mode it carries the list marker its Markdown
    source would have had -- `<LI><s>- </s>one</LI>` for a bullet,
    `<LI><s>1. </s>one</LI>` for a numbered item, with a literal newline
    between siblings (all three confirmed by running the real parser).
    Without the marker the whole list unparses to bare, run-together text,
    so editing and saving a migrated post flattened every list in it."""
    marker = f"{number}. " if number is not None else "- "
    sublist = _render_list_item_with_sublists(node, editable, len(marker))
    if sublist is not None:
        inner = sublist
    elif any(isinstance(c, Tag) and c.name.lower() in _BLOCK_TAGS for c in node.children):
        inner = _render_block_children(node.children, editable)
    else:
        inner = _render_inline_children(node, editable).strip()
    if not editable:
        return f"<LI>{inner}</LI>" if inner else "<LI></LI>"
    return f"<LI><s>{marker}</s>{inner}</LI>"


def _render_list_item_with_sublists(node: Tag, editable: bool, indent: int) -> Optional[str]:
    """An item that is some inline text followed by nested lists (`<li>a<ul>…</ul></li>`), in
    the tight shape the real parser gives `- a\\n  - b`: the text, then each sub-list on its own
    line indented under the item's marker (`<LI><s>- </s>a\\n  <LIST>…</LIST></LI>`). Rendered
    as paragraphs instead (the general block path), an edit flattened the sub-list into the
    outer one. None when the item has any other block content, or text after a sub-list."""
    lead: list[Any] = []
    lists: list[Tag] = []
    for child in node.children:
        if isinstance(child, Tag) and child.name.lower() in ("ul", "ol"):
            lists.append(child)
        elif lists:
            if isinstance(child, Tag) or str(child).strip():
                return None
        elif isinstance(child, Tag) and child.name.lower() in _BLOCK_TAGS:
            return None
        else:
            lead.append(child)
    if not lists:
        return None
    text = "".join(_render_inline(c, editable) for c in lead).strip()
    pad = "\n" + " " * indent if editable else ""
    parts = [text] if text else []
    for lst in lists:
        rendered = _render_block(lst, editable)
        if rendered:
            parts.append(rendered.replace("\n", pad) if editable else rendered)
    return pad.join(parts)


def _centered(body: str, editable: bool) -> str:
    """flarum/bbcode adds CENTER (but not RIGHT/JUSTIFY/ALIGN), so centring
    is the one text-alignment IPS uses that has a real destination. Real
    shape, from running the parser: `<CENTER><s>[center]</s><p>x</p>
    <e>[/center]</e></CENTER>` -- block-level, wrapping whole paragraphs."""
    if not body:
        return ""
    if editable:
        return f"<CENTER><s>[center]</s>{body}<e>[/center]</e></CENTER>"
    return f"<CENTER>{body}</CENTER>"


# Markdown's pipe-table separator row is what carries column alignment, so
# these are the only three alignments a table can round-trip through an edit.
# PipeTables' own `align` attribute filter also accepts "justify", but there
# is no separator-row spelling for it, so it is deliberately dropped rather
# than emitted in a form the editor would silently lose.
_TABLE_ALIGN_SEPARATOR = {"left": ":--", "center": ":-:", "right": "--:"}

# A line break at the very start or end of a cell renders as a blank line
# inside it, and costs the table its byte-identical round trip for nothing.
_TABLE_CELL_EDGE_BREAK_RE = re.compile(r"^(?:\s*<br/>)+|(?:<br/>\s*)+$")


def _table_align(cell: Tag) -> Optional[str]:
    value = _css_declarations(cell).get("text-align") or cell.get("align")
    if isinstance(value, str) and value.strip().lower() in _TABLE_ALIGN_SEPARATOR:
        return value.strip().lower()
    return None


def _table_rows(node: Tag) -> list[tuple[Tag, list[Tag]]]:
    """Rows belonging to *this* table, not to one nested inside it. The
    `<CODE>` fallback below never needed the distinction (it flattens
    everything to text either way); real `<TR>`/`<TD>` markup does."""
    rows = []
    for tr in node.find_all("tr"):
        if tr.find_parent("table") is not node:
            continue
        cells = [c for c in tr.find_all(["td", "th"]) if c.find_parent("tr") is tr]
        if cells:
            rows.append((tr, cells))
    return rows


def _render_table(node: Tag, editable: bool) -> str:
    """Real `<TABLE>` markup, for a target that has fof/formatting's
    PipeTables plugin (see _PIPE_TABLES_AVAILABLE).

    Shape confirmed by running the real parser (`test/s9e_check`), including
    the `<i>` ignored-text nodes holding the pipe delimiters and the
    separator row.

    Markdown's pipe-table syntax is narrower than HTML's, and the real data
    is mostly outside it -- of 35 tables in the validated dataset only 7 have
    a header row, and 33 cells contain a line break, neither of which a pipe
    table can express. So the round trip is handled in two tiers rather than
    being all-or-nothing:

    - Where the table *is* expressible (a header row, at least two columns,
      and no cell containing a line break or a literal `|`), the separator
      row goes out too and the whole thing unparses and re-parses
      byte-identically.
    - Otherwise the pipe delimiters still go out but the separator row does
      not, so editing a post degrades the table to the readable
      `| a | b |`-per-line text it came from rather than to every cell in a
      row run together with no separators at all -- which is what emitting
      the tags bare would give, and is the one genuinely destructive option.

    Two further narrowings, both because Markdown cannot express the
    alternative: alignment is per *column* (taken from the header row, or
    the first row when there is no header) rather than per cell, and body
    cells are always `<TD>` even where IPS used a `<th>` row header.
    """
    rows = _table_rows(node)
    if not rows:
        return ""
    # A table whose every cell is empty has nothing to show; let the caller
    # drop it the way an empty paragraph is dropped.
    if not any(c.get_text(strip=True) for _, cells in rows for c in cells):
        return ""
    head_tr, head_cells = rows[0]
    has_header = (head_tr.find_parent("thead") is not None
                  or all(c.name.lower() == "th" for c in head_cells))
    header, body = ((head_cells, [cells for _, cells in rows[1:]]) if has_header
                    else (None, [cells for _, cells in rows]))
    aligns = [_table_align(c) for c in (header if header is not None else body[0])]

    def cells_xml(cells: list[Tag], tag_name: str) -> list[str]:
        out = []
        for index, node_ in enumerate(cells):
            align = aligns[index] if index < len(aligns) else None
            attr = f' align="{align}"' if align else ""
            inner = _TABLE_CELL_EDGE_BREAK_RE.sub(
                "", _render_inline_children(node_, editable).strip()).strip()
            out.append(f"<{tag_name}{attr}>{inner}</{tag_name}>")
        return out

    head_parts = cells_xml(header, "TH") if header is not None else []
    body_parts = [cells_xml(cells, "TD") for cells in body]
    # A pipe table needs at least two columns -- PipeTables' own delimiter-row
    # regex (Parser.php's isDelimiterRow) requires one `|` separator minimum,
    # so `| a |\n|:--|\n| 1 |` is not a table to the real parser, it is a
    # paragraph of literal pipes. Confirmed by running it.
    faithful = (editable and header is not None and len(head_parts) >= 2
                and not any("<br/>" in part or "|" in part
                            for parts in [head_parts] + body_parts for part in parts))

    def row(parts: list[str]) -> str:
        if editable:
            return "<TR><i>| </i>" + "<i> | </i>".join(parts) + "<i> |</i></TR>"
        return "<TR>" + "".join(parts) + "</TR>"

    out = "<TABLE>"
    if header is not None:
        out += f"<THEAD>{row(head_parts)}</THEAD>"
        if faithful:
            sep = "|" + "|".join(_TABLE_ALIGN_SEPARATOR.get(a or "", "---")
                                 for a in (aligns + [None] * len(header))[:len(header)]) + "|"
            # Leading newline *inside* the <i>, trailing one outside, exactly
            # as the parser emits it -- the <i> renders as nothing, so moving
            # the leading newline out would render one blank line too many
            # and break byte-identity. _line_prefixed() splits this element
            # in half when a table sits inside a quote; harmless, checked.
            out += f"<i>\n{_esc(sep)}</i>\n"
        elif editable:
            out += "\n"
    if body_parts:
        out += "<TBODY>" + ("\n" if editable else "").join(row(p) for p in body_parts) + "</TBODY>"
    return out + "</TABLE>"


def _is_spoiler(node: Tag) -> bool:
    classes = node.get("class") or []
    if isinstance(classes, str):
        classes = classes.split()
    return "ipsSpoiler" in classes or node.has_attr("data-ipsspoiler")


def _render_block(node: Tag, editable: bool = False) -> str:
    name = node.name.lower()
    align = _css_declarations(node).get("text-align") if node.has_attr("style") else None
    if name == "p":
        inner = _render_inline_children(node, editable).strip()
        if not inner:
            return ""
        return _centered(f"<p>{inner}</p>", editable) if align == "center" else f"<p>{inner}</p>"
    if name in ("div", "figure", "figcaption", "tbody", "thead"):
        if name == "div" and _is_spoiler(node):
            # IPS renders a spoiler as a header div (the "Spoiler" /
            # "Reveal hidden contents" toggle chrome, plus an <a href="#">)
            # followed by a contents div. Recursing straight through -- what
            # this did before -- dumped both as ordinary paragraphs, so the
            # hidden content was published in the clear and the toggle label
            # became stray body text. SPOILER is a real Litedown tag
            # (Blocks.php's `>!` marker, rendering as <details class=
            # "spoiler">), so the contents get a genuine spoiler again.
            # 289 real posts contain one.
            contents = node.find(class_="ipsSpoiler_contents")
            inner = _render_block_children(
                (contents or node).children if contents is not None
                else (c for c in node.children
                      if not (isinstance(c, Tag) and "ipsSpoiler_header" in (c.get("class") or []))),
                editable,
            )
            if not inner:
                return ""
            return f"<SPOILER>{_line_prefixed(inner, '>!') if editable else inner}</SPOILER>"
        body = _render_block_children(node.children, editable)
        return _centered(body, editable) if align == "center" and body else body
    if name == "blockquote":
        inner = _render_block_children(node.children, editable)
        if not inner:
            text = _render_inline_children(node, editable).strip()
            inner = f"<p>{text}</p>" if text else ""
        if not inner:
            return ""
        return f"<QUOTE>{_line_prefixed(inner, '>') if editable else inner}</QUOTE>"
    if name in ("ul", "ol"):
        ordered = name == "ol"
        rendered = []
        for index, li in enumerate(node.find_all("li", recursive=False), 1):
            rendered.append(_render_list_item(li, editable, index if ordered else None))
        kept = [r for r in rendered if r]
        # A list whose items hold paragraphs is a "loose" list: from the parser, `- one\n\n- two`
        # -> `<LI><s>- </s><p>one</p></LI>\n\n<LI>...`. Looseness belongs to the whole list, so
        # one that mixes both kinds keeps the tight separator.
        loose = editable and bool(kept) and all(re.match(r"<LI><s>[^<]*</s><p>", r) for r in kept)
        items = ("\n\n" if loose else "\n").join(kept) if editable else "".join(rendered)
        if not items:
            return ""
        return f'<LIST type="decimal">{items}</LIST>' if ordered else f"<LIST>{items}</LIST>"
    if name == "li":
        return _render_list_item(node, editable, None)
    if name == "pre":
        code_el = node.find("code")
        # Trailing newlines inside <pre> are invisible in HTML but become a
        # stray blank line before the closing fence once unparsed, so a
        # round-tripped code block would grow one every edit.
        text = (code_el or node).get_text().rstrip("\r\n")
        # IPS records the syntax-highlighting language as a `lang-xxx` class
        # on the <pre> (e.g. `ipsCode prettyprint lang-css`), and CODE takes
        # a real `lang` attribute -- rendering as `<code class="language-
        # css">`, which is exactly what Flarum's highlight.js loader keys
        # off. Previously dropped.
        lang = ""
        for c in (node.get("class") or []) + ((code_el.get("class") if code_el else None) or []):
            m = re.fullmatch(r"(?:lang|language)-([A-Za-z0-9_+-]{1,20})", c)
            if m:
                lang = m.group(1).lower()
                break
        lang_attr = f' lang="{html_escape(lang, quote=True)}"' if lang else ""
        if editable:
            # Real shape, from the parser: the newline after the opening
            # fence and the one before the closing fence are their own
            # ignored-text nodes -- `<CODE lang="css"><s>```css</s><i>\n</i>
            # body<i>\n</i><e>```</e></CODE>`. Without them the unparsed
            # Markdown collapses onto the fence line and re-parses as a
            # language name rather than code.
            fence = _fence_delimiter(text)
            return (f"<CODE{lang_attr}><s>{fence}{_esc(lang)}</s><i>\n</i>"
                    f"{_esc(text)}<i>\n</i><e>{fence}</e></CODE>")
        return f"<CODE{lang_attr}>{_esc(text)}</CODE>"
    if name in ("h1", "h2", "h3", "h4", "h5", "h6"):
        inner = _render_inline_children(node, editable).strip()
        tag = name.upper()
        if not inner:
            return ""
        if editable and "\n" not in inner:
            # Real shape, from the parser: `## Title` -> `<H2><s>## </s>Title</H2>`. Text after
            # the marker that would start a list or quote elsewhere (`- `, `1. `, `> `, `#`)
            # stays literal there. A trailing `#` doesn't: Markdown strips the run of #s that
            # ends a heading, even with no space before it (`## C#` parses as "C"), so the last
            # one is escaped. A heading holding a line break has no Markdown form; it keeps
            # the marker-less tag below, which renders the same.
            if inner.endswith("#"):
                inner = inner[:-1] + _md_esc("#")
            return f"<{tag}><s>{'#' * int(name[1])} </s>{inner}</{tag}>"
        return f"<{tag}>{inner}</{tag}>"
    if name == "hr":
        # From the parser: `---` -> `<HR>---</HR>`, the rule's Markdown kept as its text, which an
        # edit needs; an empty <HR/> unparses to nothing.
        return "<HR>---</HR>" if editable else "<HR/>"
    if name == "table":
        if _PIPE_TABLES_AVAILABLE:
            return _render_table(node, editable)
        # Flarum core has no table tag, and an unknown <TABLE> renders as
        # run-together cells rather than degrading usefully, so without
        # fof/formatting's PipeTables plugin a plain-text code block keeps
        # the grid readable.
        rows = []
        for tr in node.find_all("tr"):
            # A code block is flat text, so take each cell's *text* rather
            # than its rendered XML. Rendering it and then _esc()-ing the
            # result (what this did before) leaked whole escaped tags into
            # the block -- a real cell in the validated dataset came out as
            # `&lt;COLOR color="#ff0000"&gt;&lt;s&gt;[color=#ff0000]...`
            # instead of `54.1`. Whitespace collapses for the same reason:
            # one row is one line, so an embedded line break can't stay.
            cells = [" ".join(td.get_text().split()) for td in tr.find_all(["td", "th"])]
            rows.append(" | ".join(c for c in cells if c))
        text = "\n".join(r for r in rows if r)
        return f"<CODE>{_esc(text)}</CODE>" if text else ""
    # Unknown block-ish tag: recurse transparently.
    return _render_block_children(node.children, editable)


def _plain_block(node: Tag) -> list[str]:
    name = node.name.lower()
    if name in ("div", "figure", "figcaption", "tbody", "thead", "blockquote"):
        return _plain_block_children(node.children)
    if name in ("ul", "ol"):
        out: list[str] = []
        for li in node.find_all("li", recursive=False):
            out.extend(_plain_block(li))
        return out
    if name == "li":
        has_block = any(isinstance(c, Tag) and c.name.lower() in _BLOCK_TAGS for c in node.children)
        if has_block:
            return _plain_block_children(node.children)
        text = node.get_text().strip()
        return [text] if text else []
    if name == "hr":
        return ["———"]
    text = node.get_text().strip()
    return [text] if text else []


def _plain_block_children(nodes: Iterable[Any]) -> list[str]:
    paragraphs: list[str] = []
    buffer: list[str] = []

    def flush() -> None:
        text = "".join(buffer).strip()
        buffer.clear()
        if text:
            paragraphs.append(text)

    for node in nodes:
        if isinstance(node, PreformattedString):
            continue
        if isinstance(node, NavigableString):
            if str(node).strip():
                buffer.append(str(node))
            continue
        if not isinstance(node, Tag):
            continue
        if node.name.lower() in _BLOCK_TAGS:
            flush()
            paragraphs.extend(_plain_block(node))
        else:
            buffer.append(node.get_text())
    flush()
    return paragraphs


# Every "rich" tag this renderer emits (STRONG/EM/DEL/URL/IMG/QUOTE/LIST/LI/
# CODE/C/H1-H6/HR) is uppercase; the only lowercase elements it ever produces
# are the structural `<p>` and `<br/>`. That mirrors a real, load-bearing
# distinction in Flarum's actual stored format (verified against
# s9e/TextFormatter's Parser source: `$tagName = ($this->isRich) ? 'r' : 't'`,
# where `isRich` flips true the moment *any* tag is emitted) — plain
# paragraphs/line-breaks alone are wrapped in `<t>...</t>`, but the moment
# any real formatting appears anywhere in the post, the whole document's
# root becomes `<r>...</r>` instead. Getting this wrong risks Flarum not
# recognizing the content as parsed at all. This check is why: it looks for
# that same signal (any uppercase tag) rather than hardcoding one root tag.
_RICH_TAG_RE = re.compile(r"<[A-Z]")


def _wrap_content(body: str) -> str:
    body = body.strip() or f"<p>{ZERO_WIDTH_SPACE}</p>"
    root_tag = "r" if _RICH_TAG_RE.search(body) else "t"
    return f"<{root_tag}>{body}</{root_tag}>"


def html_to_flarum_content(html: Optional[str], mode: str = "rich") -> str:
    """cleaned IPS HTML -> best-effort Flarum stored content XML.

    mode="plain" ignores all formatting and stores escaped paragraph text
    only — always valid, never mis-rendered, useful if `rich` mode's guessed
    tag vocabulary doesn't match your Flarum version's formatter.

    mode="rich-editable" is "rich" plus hand-built `<s>`/`<e>` Markdown-
    delimiter markers around STRONG/EM/DEL/URL/IMG/C content (see
    `_INLINE_TAG_DELIM`/`_code_span_delimiter`) and around a multi-line
    CODE block, always modeled as fenced (see `_fence_delimiter`) -- lets a
    migrated post still be re-edited through Flarum's Markdown-
    reconstruction flow; lists, quotes, headings and the other block tags
    get theirs in _render_block() and its helpers. Optional and off by default.
    """
    html = (html or "").strip()
    if mode == "plain":
        if html == "":
            return f"<t><p>{ZERO_WIDTH_SPACE}</p></t>"
        soup = _soup_fragment(html)
        root = soup.find(id="ips-root")
        paragraphs = _plain_block_children(root.children) if root is not None else [re.sub("<[^>]+>", "", html)]
        paragraphs = [p.strip() for p in paragraphs if p.strip()]
        body = "\n\n".join(f"<p>{_esc(p)}</p>" for p in paragraphs) or f"<p>{ZERO_WIDTH_SPACE}</p>"
        return f"<t>{body}</t>"

    if html == "":
        return f"<t><p>{ZERO_WIDTH_SPACE}</p></t>"
    soup = _soup_fragment(html)
    root = soup.find(id="ips-root")
    if root is None:
        return f"<t><p>{_esc(html)}</p></t>"
    return _wrap_content(_render_body(root.children, mode == "rich-editable"))


def clean_and_render(html: Optional[str], mode: str = "rich", prefix_author: Optional[str] = None) -> str:
    """`clean_ips_html()` + `html_to_flarum_content()` fused into a single
    BeautifulSoup/lxml parse instead of two — used by the posts and
    signatures phases. Profiling a real 20K-post sample after the database
    write path was batched found this
    double-parse was the single largest remaining cost, ~47% of total time.

    `prefix_author`, if given, prepends an "Originally posted by X"
    paragraph built directly as DOM nodes (for posts and PMs that arrive
    without an author: guests, and members who weren't migrated) —
    avoids string-concatenating raw HTML and needing a third parse for it.
    """
    soup, root = _clean_ips_dom(html)
    if root is None:
        stripped = (html or "").strip()
        fallback = sanitize_html(stripped) if stripped else ""
        if fallback == "":
            return f"<t><p>{ZERO_WIDTH_SPACE}</p></t>"
        if mode == "plain":
            text = re.sub("<[^>]+>", "", fallback).strip()
            return f"<t><p>{_esc(text)}</p></t>" if text else f"<t><p>{ZERO_WIDTH_SPACE}</p></t>"
        return f"<t><p>{_esc(fallback)}</p></t>"

    if prefix_author:
        cite = soup.new_tag("p")
        strong = soup.new_tag("strong")
        strong.string = f"Originally posted by {prefix_author}"
        cite.append(strong)
        root.insert(0, cite)

    if mode == "plain":
        paragraphs = [p.strip() for p in _plain_block_children(root.children) if p.strip()]
        body = "\n\n".join(f"<p>{_esc(p)}</p>" for p in paragraphs) or f"<p>{ZERO_WIDTH_SPACE}</p>"
        return f"<t>{body}</t>"

    return _wrap_content(_render_body(root.children, mode == "rich-editable"))


def safe_clean_and_render(html: Optional[str], mode: str = "rich",
                           prefix_author: Optional[str] = None) -> tuple[str, bool]:
    """clean_and_render(), but never lets a pathologically deep HTML tree (a
    "quote pyramid" of nested blockquotes, in practice) take down the whole
    migration with a RecursionError -- Python's rendering here (_render_block
    <-> _render_block_children, and _plain_block_children) is recursive with
    depth proportional to HTML nesting depth, and the standard library's
    default recursion limit is finite. Not seen once across the real
    ~324K-post dataset this tool is validated against, but
    cheap to guard unconditionally rather than assume no one else's export
    ever nests deeper. Falls back to a flat, tag-stripped plain paragraph for
    just that one post/signature -- via sanitize_html()'s pure regex
    substitution, deliberately not any BeautifulSoup-based path, so the
    fallback itself can't also hit the recursion limit. Returns
    (content, degraded) so the caller can log a diagnostic when degraded.

    Deliberately does NOT raise sys.setrecursionlimit() to "fix" this at the
    source: doing so without also increasing the OS thread stack size trades
    a clean, catchable RecursionError for a hard interpreter segfault once
    actual recursion depth gets close to the raised limit -- worse than the
    problem it's meant to solve.
    """
    try:
        return clean_and_render(html, mode, prefix_author=prefix_author), False
    except RecursionError:
        stripped = (html or "").strip()
        fallback = sanitize_html(stripped) if stripped else ""
        text = re.sub(r"\s+", " ", re.sub("<[^>]+>", " ", fallback)).strip()
        if prefix_author:
            text = f"Originally posted by {prefix_author}: {text}" if text else f"Originally posted by {prefix_author}"
        body = f"<p>{_esc(text)}</p>" if text else f"<p>{ZERO_WIDTH_SPACE}</p>"
        return f"<t>{body}</t>", True


_ROOT_TAG_RE = re.compile(r"^<(r|t)>(.*)</\1>$", re.DOTALL)


def substitute_attachment_tokens(content: str, previews: dict[int, Callable[[Optional[int]], str]],
                                 used_ids: set[int]) -> str:
    """Port of IpsAssets::substitute(): replace inline placeholder tokens
    with their attachment's markup, then append any attachment that had no
    inline placeholder (a plain, non-embedded attachment) at the end.

    Unwraps the root tag first and re-derives it via `_wrap_content()`
    afterwards rather than patching the closing tag in place: an
    attachment's markup can itself contain a tag (an `<URL>` in `rich`
    mode), which — same as any other tag appearing anywhere in the body —
    can turn an otherwise plain (`<t>`-rooted) post into a rich one."""

    root_match = _ROOT_TAG_RE.match(content)
    body = root_match.group(2) if root_match else content

    def repl(m: re.Match) -> str:
        attach_id = int(m.group(1))
        markup = previews.get(attach_id)
        if not markup:
            return "[attachment unavailable]"
        block_ok = _open_tags(body[:m.start()])[-1:] in ([], ["p"], ["LI"], ["QUOTE"], ["SPOILER"])
        return markup(int(m.group(2)) if m.group(2) else None, block_ok=block_ok)

    body = _ATTACHMENT_TOKEN_RE.sub(repl, body)
    leftover = [aid for aid in previews if aid not in used_ids]
    if leftover:
        # "\n\n" between sibling <p>s, same as _render_block_children -- see
        # its comment for why (real Litedown's own block-separator
        # convention, load-bearing for Markdown reconstruction on edit).
        body += "\n\n" + "\n\n".join(f"<p>{previews[aid](None, block_ok=True)}</p>" for aid in leftover)
    return _wrap_content(_lift_file_widgets(body))


def _open_tags(xml: str) -> list[str]:
    """The elements still open at the end of an XML fragment, outermost first, leaving out the
    `s`/`e`/`i` markup markers."""
    stack: list[str] = []
    for tag in re.findall(r"<(/?)([A-Za-z][\w-]*)[^>]*?(/?)>", xml):
        closing, name, empty = tag
        if empty or name in ("s", "e", "i"):
            continue
        if closing:
            if name in stack:
                del stack[len(stack) - 1 - stack[::-1].index(name):]
        else:
            stack.append(name)
    return stack


_UPL_FILE_RE = re.compile(r"<UPL-FILE\b[^>]*>.*?</UPL-FILE>", re.S)


def _lift_file_widgets(body: str) -> str:
    """Close the paragraph around each fof/upload download widget (UPL-FILE), as the real parser
    does: the widget is a <div>, which can't sit inside a <p>. Real shapes, from the parser:
    `Before [upl-file]…[/upl-file] after` -> `<p>Before</p> <UPL-FILE>…</UPL-FILE> <p>after</p>`,
    and a widget on its own line drops the line break beside it, the newline moving outside:
    `<p>Line</p>\n<UPL-FILE>…</UPL-FILE>\n<p>more</p>`. A paragraph left empty goes."""
    def split(m: re.Match) -> str:
        inner = m.group(1)
        if "<UPL-FILE" not in inner:
            return m.group(0)
        texts, widgets = _UPL_FILE_RE.split(inner), _UPL_FILE_RE.findall(inner)
        out: list[str] = []
        for i, text in enumerate(texts):
            gap_after = ""
            if i > 0:   # just after widget i-1: its whitespace and line break go outside
                lead = re.match(r"\s*(<br/>)?\s*", text)
                gap_after = "\n" if lead.group(1) else lead.group(0)
                text = text[lead.end():]
            gap_before = ""
            if i < len(widgets):   # just before widget i: the same, from the other side
                tail = re.search(r"\s*(<br/>)?\s*$", text)
                gap_before = "\n" if tail.group(1) else tail.group(0)
                text = text[:tail.start()]
            out.append(gap_after)
            if text.strip():
                out.append(f"<p>{text}</p>")
                out.append(gap_before)
            elif i < len(widgets) and i > 0:
                out[-1] = out[-1] or gap_before   # two widgets with nothing between: one gap
            if i < len(widgets):
                out.append(widgets[i])
        return "".join(out)
    return re.sub(r"<p>(.*?)</p>", split, body, flags=re.S)


def substitute_quote_tokens(content: str, post_map: dict[int, int],
                             post_target_info: dict[int, tuple[int, int]],
                             dst: MySQLConn, mode: str = "rich") -> tuple[str, list[int]]:
    """Resolves quote_ref_placeholder() tokens into real Flarum POSTMENTION
    citations, once the quoted post's target id is known. A POSTMENTION's
    rendering is entirely self-contained in its own stored attributes
    (`displayname`/`discussionid`/`number`/`id` — checked directly against
    ConfigureMentions.php's XSLT template: it renders straight from `@id`
    etc., no live database lookup happens at render time the way there is
    at *parse* time for a freshly-typed mention) — so this embeds all four
    once, and nothing else ever needs to refresh them.

    mode="rich-editable" additionally wraps the displayname content with
    `<s>`/`<e>` markers matching a real mention's actual Markdown source
    (verified against ConfigureMentions.php's own
    `POST_MENTION_WITH_DISPLAY_NAME_REGEX` and the generic Preg plugin's
    `addTagPair` mechanism it's built on): opener `@"`, the display name as
    literal reconstructable content, closer `"#p<id>`. Safe to
    Markdown-escape that content the same way as IMG's alt text (`_esc_md`)
    for the same reason: POSTMENTION's real render template is
    attribute-only (`<xsl:value-of select="@displayname"/>`, no
    `<xsl:apply-templates/>`), so this inner content is invisible to
    display regardless.

    `post_target_info` is this run's own (target_post_id -> (discussion_id,
    number)) cache, populated as each batch flushes; a resumed run's earlier
    posts won't be in it, so this falls back to a direct lookup for a cache
    miss — only paid for a quote whose target wasn't set by this same
    process, not for the other ~80% of posts with no quote at all.

    Returns (new_content, mentioned_target_post_ids) so the caller can also
    populate post_mentions_post for the ones that resolved — unrelated to
    rendering (that pivot only powers "mentioned this post" indicators/
    notifications), so its own table missing doesn't block the citation
    itself from working.

    Same unwrap/substitute/rewrap treatment as substitute_attachment_tokens,
    for the same reason: a resolved POSTMENTION is a real tag, which — like
    any other tag appearing anywhere in the body — can turn an otherwise
    plain (`<t>`-rooted) post into a rich one."""
    mentioned: list[int] = []

    def repl(m: re.Match) -> str:
        source_pid = int(m.group(1))
        b64 = m.group(2)
        try:
            displayname = base64.urlsafe_b64decode(b64 + "=" * (-len(b64) % 4)).decode("utf-8")
        except Exception:
            displayname = ""
        target_id = post_map.get(source_pid)
        if not target_id:
            return ""
        info = post_target_info.get(target_id)
        if info is None:
            row = dst.fetchone("SELECT discussion_id, number FROM posts WHERE id=%s", (target_id,))
            if not row:
                return ""
            info = (int(row["discussion_id"]), int(row["number"]))
            post_target_info[target_id] = info
        discussion_id, number = info
        mentioned.append(target_id)
        display_attr = html_escape(displayname, quote=True)
        # Alphabetical, as s9e stores them (see the IMG note in _render_inline()).
        attrs = (f'discussionid="{discussion_id}" displayname="{display_attr}" '
                 f'id="{target_id}" number="{number}"')
        if mode == "rich-editable":
            closer = _esc(f'"#p{target_id}')
            return f'<POSTMENTION {attrs}><s>@"</s>{_esc_md(displayname)}<e>{closer}</e></POSTMENTION>'
        return f"<POSTMENTION {attrs}/>"

    root_match = _ROOT_TAG_RE.match(content)
    body = root_match.group(2) if root_match else content
    body = _QUOTE_REF_TOKEN_RE.sub(repl, body)
    return _wrap_content(body), mentioned


def substitute_user_mention_tokens(content: str,
                                   user_map: Optional[dict[int, int]]) -> tuple[str, list[int]]:
    """Resolves user_mention_placeholder() tokens into real Flarum USERMENTION
    tags: `<USERMENTION displayname="Name" id="N">@"Name"#N</USERMENTION>`, the
    form real Flarum stores for a `@"Name"#N` mention (ground truth:
    test/s9e_check `php check.php parse`). Unlike POSTMENTION there are no
    `<s>`/`<e>` markers in any mode: the tag's text *is* its Markdown source,
    so it unparses back to `@"Name"#N` on edit. flarum/mentions replaces the
    display name (and adds the profile slug) from the live user at render
    time, so a member renamed later still shows correctly.

    It finds that user through the post's `mentionsUsers` relation whenever
    the API has loaded it (post lists do), i.e. the post_mentions_user table:
    a mention without its row there renders as a deleted user. So the caller
    adds one for every target id returned.

    A member who wasn't migrated -- or every member, with user_map=None, for
    content that isn't a post (signatures) -- keeps the mention as the plain
    "@Name" text it always got before, escaped as any other text node is.

    IPS sometimes runs a mention straight into the next word
    (`@name</a>what`), which displays the same either way but wouldn't
    survive an edit: Flarum's mention regex needs a non-word character on both
    sides (`\\B@...#123\\b`), so `@"name"#36what` reparses as plain text. A
    space goes in on whichever side touches a word character, as Flarum's own
    composer always leaves one.
    Same unwrap/substitute/rewrap as substitute_quote_tokens(), for the same
    reason: a real tag can turn a plain (`<t>`) post into a rich one."""
    mentioned: list[int] = []

    def repl(m: re.Match) -> str:
        member_id = int(m.group(1))
        b64 = m.group(2)
        try:
            name = base64.urlsafe_b64decode(b64 + "=" * (-len(b64) % 4)).decode("utf-8")
        except Exception:
            name = ""
        target_id = user_map.get(member_id) if user_map else None
        if not target_id or not name:
            return _esc("@" + name)
        if target_id not in mentioned:
            mentioned.append(target_id)
        source = f'@"{name}"#{target_id}'
        before = " " if m.start() > 0 and _ASCII_WORD_CHAR_RE.match(body, m.start() - 1) else ""
        after = " " if _ASCII_WORD_CHAR_RE.match(body, m.end()) else ""
        return (f'{before}<USERMENTION displayname="{html_escape(name, quote=True)}" id="{target_id}">'
                f'{_esc(source)}</USERMENTION>{after}')

    root_match = _ROOT_TAG_RE.match(content)
    body = root_match.group(2) if root_match else content
    body = _USER_MENTION_TOKEN_RE.sub(repl, body)
    return _wrap_content(body), mentioned


# ───────────────────────────── attachments & avatars ───────────────────────

class IpsAssetUnavailable(RuntimeError):
    pass


_MIME_EXTENSIONS = {
    "image/jpeg": "jpg", "image/png": "png", "image/gif": "gif", "image/webp": "webp",
    "image/avif": "avif", "application/pdf": "pdf", "application/zip": "zip",
    "application/x-rar": "rar", "application/vnd.rar": "rar", "application/x-7z-compressed": "7z",
    "text/plain": "txt", "text/csv": "csv", "application/msword": "doc",
    "application/vnd.openxmlformats-officedocument.wordprocessingml.document": "docx",
    "application/vnd.ms-excel": "xls",
    "application/vnd.openxmlformats-officedocument.spreadsheetml.sheet": "xlsx",
    "application/vnd.ms-powerpoint": "ppt",
    "application/vnd.openxmlformats-officedocument.presentationml.presentation": "pptx",
    "audio/mpeg": "mp3", "video/mp4": "mp4", "application/octet-stream": "bin",
}
# Images copied byte-for-byte into the public tree (avatars without Pillow, custom emoji).
_AVATAR_EMOJI_IMAGE_EXTENSIONS = {"image/jpeg": "jpg", "image/png": "png", "image/gif": "gif",
                                  "image/webp": "webp"}
_UNSUPPORTED_MIMES = {"image/svg+xml", "text/html", "application/xhtml+xml",
                      "application/x-httpd-php", "text/x-php"}
_ZIP_OFFICE_EXTS = {"docx", "xlsx", "pptx", "zip"}


def safe_extension(mime: str, filename_hint: str) -> str:
    """Port of IpsAssets::safeExtension(): map a sniffed MIME type to a safe
    extension, rejecting the small set of active-content types IPS might
    still have stored (SVG/HTML/PHP)."""
    mime = (mime or "").lower()
    if mime in _UNSUPPORTED_MIMES:
        raise IpsAssetUnavailable(f"Unsupported active attachment MIME type {mime}.")
    if mime == "application/zip":
        hinted = os.path.splitext(filename_hint or "")[1].lstrip(".").lower()
        if hinted in _ZIP_OFFICE_EXTS:
            return hinted
        return "zip"
    return _MIME_EXTENSIONS.get(mime, "bin")


_MAGIC_SNIFFERS: list[tuple[bytes, str]] = [
    (b"\xff\xd8\xff", "image/jpeg"),
    (b"\x89PNG\r\n\x1a\n", "image/png"),
    (b"GIF87a", "image/gif"),
    (b"GIF89a", "image/gif"),
    (b"%PDF", "application/pdf"),
    (b"PK\x03\x04", "application/zip"),
    (b"Rar!\x1a\x07", "application/x-rar"),
    (b"7z\xbc\xaf\x27\x1c", "application/x-7z-compressed"),
    (b"ID3", "audio/mpeg"),
]


_SCRIPT_SIGNATURES = (b"<?php", b"<?=", b"<script", b"<%", b"<!doctype html", b"<html")


def sniff_mime(path: str, filename_hint: str) -> str:
    """Small pure-Python magic-byte sniffer covering the same type set as the
    PHP tool's finfo-based detection, without a libmagic dependency.

    Falls back to extension-based guessing (`mimetypes`) only after also
    checking the actual content for a script opener — a webshell saved as
    "cute_cat.jpg" has no image magic bytes, and extension alone would
    otherwise wave it through as image/jpeg. Worth being paranoid about
    specifically because IPS/attachment directories are exactly where a
    previously-compromised forum tends to have picked up exactly this kind
    of file."""
    try:
        with open(path, "rb") as fh:
            head = fh.read(4096)
    except OSError:
        head = b""
    magic = head[:64]
    for m, mime in _MAGIC_SNIFFERS:
        if magic.startswith(m):
            return mime
    if magic[:4] == b"RIFF" and magic[8:12] == b"WEBP":
        return "image/webp"
    if len(magic) >= 12 and magic[4:8] == b"ftyp":
        return "video/mp4"
    if magic[:2] in (b"\xff\xfb", b"\xff\xf3", b"\xff\xf2"):
        return "audio/mpeg"
    lowered = head.lower()
    if any(sig in lowered for sig in _SCRIPT_SIGNATURES):
        return "text/x-php" if (b"<?php" in lowered or b"<?=" in lowered) else "text/html"
    guessed, _ = mimetypes.guess_type(filename_hint or path)
    return guessed or "application/octet-stream"


def validate_uploads_root(uploads_root: str) -> str:
    if not uploads_root or not os.path.isdir(uploads_root) or not os.access(uploads_root, os.R_OK):
        raise RuntimeError("--uploads-root must be a readable directory.")
    real = os.path.realpath(uploads_root)
    return real


def source_asset_path(uploads_root_real: str, relative: str) -> str:
    relative_norm = relative.replace("\\", "/").lstrip("/")
    candidate = os.path.realpath(os.path.join(uploads_root_real, relative_norm))
    ok = candidate == uploads_root_real or candidate.startswith(uploads_root_real + os.sep)
    if not ok or not os.path.isfile(candidate) or not os.access(candidate, os.R_OK):
        raise IpsAssetUnavailable("IPS file is missing, unreadable, or outside --uploads-root.")
    return candidate


def safe_base_name(name: str) -> str:
    name = re.sub(r"[\x00-\x1f\x7f]+", " ", name or "")
    for ch in "[]\"'<>":
        name = name.replace(ch, "")
    name = re.sub(r"\s+", " ", name).strip()
    return (name or "attachment")[:255]


@dataclass
class CopiedAsset:
    final_path: str
    size: int
    sha256: str
    mime: str
    is_image: bool
    width: Optional[int]
    height: Optional[int]


def copy_attachment_file(state: StateStore, run_tag: str, uploads_root_real: str, files_root: str,
                          attach_row: dict, max_bytes: int) -> CopiedAsset:
    """Port of IpsAssets::reserveAttachment() + finalizeAttachment(): stream a
    single IPS attachment into Flarum's local file storage with a
    content-addressed path, verifying size + sha256 both ways so a resumed
    run can trust a partially-completed copy instead of redoing it."""
    attach_id = int(attach_row["attach_id"])
    asset = state.get_asset("attachment", attach_id)
    source = source_asset_path(uploads_root_real, str(attach_row["attach_location"]))
    size = os.path.getsize(source)
    if size > max_bytes:
        raise IpsAssetUnavailable(f"Attachment {attach_id} exceeds the {human_size(max_bytes)} processing limit.")
    mime = sniff_mime(source, str(attach_row.get("attach_file") or ""))
    ext = safe_extension(mime, str(attach_row.get("attach_file") or ""))
    token = hashlib.sha256(
        f"{run_tag}\0{attach_row.get('attach_security_key') or ''}\0{attach_row['attach_location']}".encode()
    ).hexdigest()
    final_rel = f"importer/{run_tag}/{token[:2]}/{token}.{ext}"
    target = os.path.join(files_root, *final_rel.split("/"))

    if asset is not None and asset["state"] == "finalized" and os.path.isfile(target) \
            and os.path.getsize(target) == asset["expected_size"]:
        is_image = mime.startswith("image/")
        w = h = None
        if is_image:
            w, h = _image_dimensions(target)
        return CopiedAsset(final_rel, asset["expected_size"], asset["expected_sha256"], mime, is_image, w, h)

    if os.path.isfile(target) and os.path.getsize(target) == size:
        target_hash = _sha256_file(target)
        source_hash = _sha256_file(source)
        if target_hash != source_hash:
            raise RuntimeError(f"Existing copy of attachment {attach_id} failed hash verification.")
        state.put_asset("attachment", attach_id, final_path=final_rel, expected_size=size,
                         expected_sha256=source_hash, state="finalized")
    else:
        os.makedirs(os.path.dirname(target), exist_ok=True)
        tmp = target + ".part"
        hasher = hashlib.sha256()
        with open(source, "rb") as fin, open(tmp, "wb") as fout:
            while True:
                chunk = fin.read(1024 * 1024)
                if not chunk:
                    break
                hasher.update(chunk)
                fout.write(chunk)
        if os.path.getsize(tmp) != size:
            os.unlink(tmp)
            raise RuntimeError(f"Copied attachment {attach_id} failed size verification.")
        os.replace(tmp, target)
        source_hash = hasher.hexdigest()
        state.put_asset("attachment", attach_id, final_path=final_rel, expected_size=size,
                         expected_sha256=source_hash, state="finalized")

    is_image = mime.startswith("image/")
    w = h = None
    if is_image:
        w, h = _image_dimensions(target)
    return CopiedAsset(final_rel, size, source_hash, mime, is_image, w, h)


def _sha256_file(path: str) -> str:
    hasher = hashlib.sha256()
    with open(path, "rb") as fh:
        while True:
            chunk = fh.read(1024 * 1024)
            if not chunk:
                break
            hasher.update(chunk)
    return hasher.hexdigest()


def _image_dimensions(path: str) -> tuple[Optional[int], Optional[int]]:
    try:
        from PIL import Image
        with Image.open(path) as img:
            return img.width, img.height
    except Exception:
        return None, None


def insert_fof_upload_file(dst: MySQLConn, state: StateStore, attach_row: dict, asset: CopiedAsset,
                            actor_user_id: Optional[int], base_url: str, hidden: bool) -> dict:
    """Port of IpsAssets::linkAttachment(): register the copied file with
    fof/upload so it shows up as a normal Flarum attachment, and remember the
    link so re-runs don't insert it twice."""
    attach_id = int(attach_row["attach_id"])
    existing_asset = state.get_asset("attachment", attach_id)
    if existing_asset is not None and existing_asset["state"] == "linked" and existing_asset["target_id"]:
        row = dst.fetchone("SELECT * FROM fof_upload_files WHERE id=%s", (existing_asset["target_id"],))
        if row:
            return row

    url = (base_url.rstrip("/") + "/assets/files/" + asset.final_path) if base_url else "/assets/files/" + asset.final_path
    base_name = safe_base_name(str(attach_row.get("attach_file") or os.path.basename(asset.final_path)))
    now = to_datetime(attach_row.get("attach_date") or int(time.time()))
    row = {
        "actor_id": actor_user_id,
        "base_name": base_name,
        "path": asset.final_path,
        "url": url,
        "type": asset.mime,
        "size": asset.size,
        "upload_method": "local",
        "created_at": now,
        "remote_id": None,
        "uuid": str(uuid.uuid4()),
        "tag": "image-preview" if asset.is_image else "file",
        "hidden": 1 if hidden else 0,
        "shared": 0,
        "image_width": asset.width,
        "image_height": asset.height,
    }
    # thumbnail_* are a newer addition to fof/upload's schema than some real
    # installs have -- gate on column_exists() rather than assume, same
    # reasoning as groups.position (found the same way: a real install
    # rejecting an INSERT with "Unknown column").
    if dst.column_exists("fof_upload_files", "thumbnail_url"):
        row.update({
            "thumbnail_url": None, "thumbnail_path": None,
            "thumbnail_width": None, "thumbnail_height": None,
        })
    file_id = dst.insert("fof_upload_files", row)
    state.put_asset("attachment", attach_id, target_id=file_id, state="linked")
    row["id"] = file_id
    return row


def attach_file_to_post(dst: MySQLConn, file_id: int, post_id: int) -> None:
    exists = dst.fetchone(
        "SELECT 1 FROM fof_upload_file_posts WHERE file_id=%s AND post_id=%s", (file_id, post_id)
    )
    if not exists:
        dst.insert_ignore("fof_upload_file_posts", {"file_id": file_id, "post_id": post_id})


def attachment_markup(file_row: dict, mode: str = "rich", width: Optional[int] = None,
                      block_ok: bool = False) -> str:
    """A non-image attachment becomes fof/upload's download widget, the `[upl-file]` BBCode its
    `file` template registers: `<UPL-FILE size="…" uuid="…">name</UPL-FILE>`, which Flarum
    renders from the file's uuid. The widget is a block (a <div>), and the real parser closes the
    paragraph around it, so it's only used where a block may stand (`block_ok`, decided by
    substitute_attachment_tokens(), which also splits the paragraph); anywhere else, such as
    inside bold text or a link, the file stays a plain link to it. Image attachments
    render as a real `<IMG>` embed instead of a link: that tag is core/
    bundled (stock Litedown, verified against the real Flarum source), needs no extension, and Flarum's own post-body CSS already
    scales any embedded image to fit (the same rule that already applies to
    a plain hotlinked <img> found in the original HTML, handled elsewhere in
    this renderer) — so this isn't a new risk, just reusing an existing one.

    `width` is the display width IPS gave the image (a thumbnail, or a picture scaled down).
    The image keeps it and, like IPS's thumbnail, links to the full-size file.

    `mode="plain"` skips tags entirely (just the filename as text) —
    otherwise a "plain content" post whose only content was an attachment
    would end up with a tag spliced in despite plain mode's whole point
    being zero rich tags, guaranteed-safe output."""
    filename = html_escape(str(file_row["base_name"]), quote=False)
    is_image = file_row.get("tag") == "image-preview"
    if mode == "plain":
        return f"🖼 {filename}" if is_image else f"📎 {filename} ({human_size(int(file_row.get('size') or 0))})"
    raw_url = str(file_row["url"])
    url = html_escape(raw_url, quote=True)
    size = human_size(int(file_row.get("size") or 0))
    editable = mode == "rich-editable"
    if is_image:
        image = img_xml(raw_url, str(file_row["base_name"]), width=width, editable=editable)
        if not width:
            return image
        if editable:
            return f'<URL url="{url}"><s>[url={_esc(raw_url)}]</s>{image}<e>[/url]</e></URL>'
        return f'<URL url="{url}">{image}</URL>'
    if block_ok and file_row.get("uuid"):
        # fof/upload's own label rule (AbstractTextFormatterTemplate::label()): whitespace
        # collapsed and square brackets removed, so the name can't close or open a BBCode.
        label = _esc(re.sub(r"\s+", " ", str(file_row["base_name"])).replace("[", "").replace("]", "").strip())
        size_label = fof_upload_human_size(int(file_row.get("size") or 0))
        attrs = f'size="{html_escape(size_label, quote=True)}" uuid="{html_escape(str(file_row["uuid"]), quote=True)}"'
        if editable:
            opener = _esc(f"[upl-file uuid={file_row['uuid']} size={size_label}]")
            return f"<UPL-FILE {attrs}><s>{opener}</s>{label}<e>[/upl-file]</e></UPL-FILE>"
        return f"<UPL-FILE {attrs}>{label}</UPL-FILE>"
    if editable:
        # The same Markdown-source markers the renderer gives a link: without them an edit
        # unparses the tag to nothing, so the file's link was lost the first time anyone edited
        # and saved the post. Found by the round-trip sweep.
        closer = _esc(f"]({raw_url})")
        return f'<URL url="{url}"><s>[</s>📎 {filename} ({size})<e>{closer}</e></URL>'
    return f'<URL url="{url}">📎 {filename} ({size})</URL>'


def cover_resize(img, size: int):
    from PIL import Image
    w, h = img.size
    scale = max(size / w, size / h)
    new_w, new_h = max(1, round(w * scale)), max(1, round(h * scale))
    resized = img.resize((new_w, new_h), Image.LANCZOS)
    left, top = (new_w - size) // 2, (new_h - size) // 2
    return resized.crop((left, top, left + size, top + size))


_pillow_warning_shown = False


def import_avatar(state: StateStore, dst: MySQLConn, uploads_root_real: str, avatars_root: str,
                   run_tag: str, user_id: int, source_id: int, relative_path: str) -> None:
    """Port of InvisionImporter::writeAvatar(): resize into the 100/200/300px
    webp (or gif, if animated) variants Flarum's avatar UI expects. Falls
    back to copying the original file untouched if Pillow isn't installed, once
    sniff_mime() has confirmed it is an image."""
    source = source_asset_path(uploads_root_real, relative_path)
    base = f"ips-{run_tag}-{source_id}"
    try:
        from PIL import Image
    except ImportError:
        global _pillow_warning_shown
        if not _pillow_warning_shown:
            warn("Pillow is not installed; avatars will be copied without resizing. "
                 "pip install Pillow for proper @2x/@3x variants.")
            _pillow_warning_shown = True
        # Copied as-is, so it must actually be an image, and is stored under the extension of
        # what it is rather than the source name's (`shell.php` renamed `me.jpg`, or the
        # reverse), as sniff_mime() demands of every other file copied into the public tree.
        mime = sniff_mime(source, relative_path)
        ext = _AVATAR_EMOJI_IMAGE_EXTENSIONS.get(mime)
        if ext is None:
            raise IpsAssetUnavailable(f"Avatar {relative_path!r} is not a JPEG/PNG/GIF/WebP image "
                                      f"(sniffed as {mime}); not copied.")
        os.makedirs(avatars_root, exist_ok=True)
        dest = os.path.join(avatars_root, f"{base}.{ext}")
        shutil.copyfile(source, dest)
        _set_avatar(dst, user_id, f"{base}.{ext}", False, False)
        return

    os.makedirs(avatars_root, exist_ok=True)
    with Image.open(source) as img:
        animated = getattr(img, "is_animated", False)
        if animated:
            dest = os.path.join(avatars_root, f"{base}.gif")
            img.save(dest, save_all=True)
            _set_avatar(dst, user_id, f"{base}.gif", False, False)
            return
        img = img.convert("RGBA")
        width, height = img.size
        generated: dict[str, bool] = {}
        for suffix, size in (("", 100), ("@2x", 200), ("@3x", 300)):
            if suffix != "" and (width < size or height < size):
                continue
            variant = cover_resize(img, size)
            variant.save(os.path.join(avatars_root, f"{base}{suffix}.webp"), format="WEBP")
            generated[suffix] = True
        _set_avatar(dst, user_id, f"{base}.webp", "@2x" in generated, "@3x" in generated)


def _set_avatar(dst: "MySQLConn", user_id: int, avatar_url: str, has_2x: bool, has_3x: bool) -> None:
    """`has_avatar_2x`/`has_avatar_3x` are a retina-avatar addition not present
    on every Flarum version (confirmed absent on a real 1.8.19 install:
    `Unknown column 'has_avatar_2x' in 'SET'`) -- only set them when the
    target schema actually has them, same pattern as `groups.position`."""
    row = {"avatar_url": avatar_url}
    if dst.column_exists("users", "has_avatar_2x"):
        row["has_avatar_2x"] = 1 if has_2x else 0
    if dst.column_exists("users", "has_avatar_3x"):
        row["has_avatar_3x"] = 1 if has_3x else 0
    dst.update("users", row, "id=%s", (user_id,))


# ───────────────────────────── small shared query/write helpers ───────────

EMAIL_RE = re.compile(r"^[^@\s]+@[^@\s]+\.[^@\s]+$")


def map_many_int(state: StateStore, kind: str, source_ids: Iterable[Any]) -> dict[int, int]:
    """get_map_many(), with source ids coerced back to int — every mapping
    dict in this script (group/user/tag/topic/post/attachment maps) is keyed
    by the integer IPS source id."""
    return {int(k): v for k, v in state.get_map_many(kind, source_ids).items()}


def strip_tags(s: Optional[str]) -> str:
    return re.sub("<[^>]+>", "", s or "")


def headline(s: str) -> str:
    s = re.sub(r"[-_]+", " ", s or "")
    return " ".join(w.capitalize() for w in s.split())


def tag_slug(name: str, source_id: int) -> str:
    return f"{slugify(name) or 'tag'}-{source_id}"


def intval_default(v: Any, default: int) -> int:
    if v is None:
        return default
    try:
        return int(v)
    except (TypeError, ValueError):
        return default


def sql_in(count: int) -> str:
    return ",".join(["%s"] * count)


def parse_user_mappings(raw: Optional[str]) -> dict[int, int]:
    """--user-mappings takes a JSON object `{"ips_member_id": flarum_user_id}`
    inline, or `@path/to/file.json`."""
    if not raw:
        return {}
    if raw.startswith("@"):
        with open(raw[1:], "r", encoding="utf-8") as fh:
            raw = fh.read()
    try:
        data = json.loads(raw)
    except json.JSONDecodeError as e:
        die(f"--user-mappings must be a JSON object: {e}")
    if not isinstance(data, dict):
        die("--user-mappings must be a JSON object of {source_id: target_id}.")
    out: dict[int, int] = {}
    for k, v in data.items():
        try:
            sk, tv = int(k), int(v)
        except (TypeError, ValueError):
            die("--user-mappings contains a non-integer ID.")
            return {}
        if sk <= 0 or tv <= 0:
            die("--user-mappings contains an invalid (non-positive) ID.")
        out[sk] = tv
    if len(set(out.values())) != len(out):
        die("--user-mappings: multiple source members map to the same target user.")
    return out


def group_words(src: MySQLConn, ids: list[int]) -> dict[int, str]:
    """Port of InvisionImporter::groupWords(): group titles live in
    core_sys_lang_words as translatable strings, keyed core_group_{id}."""
    if not ids:
        return {}
    keys = [f"core_group_{i}" for i in ids]
    rows = src.fetchall(
        f"SELECT word_key, word_default, word_custom FROM core_sys_lang_words "
        f"WHERE lang_id=%s AND word_app='core' AND word_key IN ({sql_in(len(keys))})",
        tuple([1, *keys]),
    )
    out: dict[int, str] = {}
    for r in rows:
        value = r["word_custom"] if r["word_custom"] not in (None, "") else r["word_default"]
        value = (value or "").strip()
        m = re.match(r"^core_group_(\d+)$", r["word_key"])
        if value and m:
            out[int(m.group(1))] = strip_tags(value)
    return out


def forum_words(src: MySQLConn, ids: list[int]) -> tuple[dict[int, str], dict[int, str]]:
    """Port of InvisionImporter::forumWords(): forum titles/descriptions live
    in core_sys_lang_words, keyed forums_forum_{id} / forums_forum_{id}_desc."""
    names: dict[int, str] = {}
    descs: dict[int, str] = {}
    if not ids or not src.table_exists("core_sys_lang_words"):
        return names, descs
    keys: list[str] = []
    for i in ids:
        keys.append(f"forums_forum_{i}")
        keys.append(f"forums_forum_{i}_desc")
    rows = src.fetchall(
        f"SELECT word_key, word_default, word_custom FROM core_sys_lang_words "
        f"WHERE lang_id=%s AND word_app='forums' AND word_key IN ({sql_in(len(keys))})",
        tuple([1, *keys]),
    )
    for r in rows:
        value = r["word_custom"] if r["word_custom"] not in (None, "") else r["word_default"]
        if not value:
            continue
        m_desc = re.match(r"^forums_forum_(\d+)_desc$", r["word_key"])
        m_name = re.match(r"^forums_forum_(\d+)$", r["word_key"])
        if m_desc:
            descs.setdefault(int(m_desc.group(1)), value)
        elif m_name:
            names.setdefault(int(m_name.group(1)), value)
    return names, descs


def profile_field_words(src: MySQLConn, ids: list[int]) -> tuple[dict[int, str], dict[int, str]]:
    keys: list[str] = []
    for i in ids:
        keys.append(f"core_pfield_{i}")
        keys.append(f"core_pfield_{i}_desc")
    rows = src.fetchall(
        f"SELECT word_key, word_default, word_custom FROM core_sys_lang_words "
        f"WHERE lang_id=%s AND word_key IN ({sql_in(len(keys))})",
        tuple([1, *keys]),
    )
    names: dict[int, str] = {}
    descs: dict[int, str] = {}
    for r in rows:
        value = strip_tags(r["word_custom"] if r["word_custom"] not in (None, "") else r["word_default"]).strip()
        m_desc = re.match(r"^core_pfield_(\d+)_desc$", r["word_key"])
        m_name = re.match(r"^core_pfield_(\d+)$", r["word_key"])
        if m_desc:
            descs[int(m_desc.group(1))] = value
        elif m_name:
            names[int(m_name.group(1))] = value
    return names, descs


# ───────────────────────────── Flarum (destination) writers ───────────────

def dst_group(dst: MySQLConn, singular: str, plural: str, color: Optional[str], position: int) -> int:
    """`position` here is really just a stand-in for the IPS source group id,
    used only to make the existing-row idempotency check below precise. Real
    Flarum core didn't have a `groups.position` column at all until a recent
    core migration (add_position_to_groups_table) added one with genuine
    display-order semantics — so it's optional here: present, use it exactly
    as before; absent (still the common case, since that migration is very
    new), fall back to matching on name alone, which is good enough for this
    script's own freshly-created groups."""
    singular, plural = limit(singular, 100), limit(plural, 100)
    has_position = dst.column_exists("groups", "position")
    if has_position:
        existing = dst.fetchone("SELECT id FROM `groups` WHERE name_singular=%s AND position=%s", (singular, position))
    else:
        existing = dst.fetchone("SELECT id FROM `groups` WHERE name_singular=%s", (singular,))
    if existing:
        return int(existing["id"])
    row = {"name_singular": singular, "name_plural": plural, "color": color, "icon": None, "is_hidden": 0}
    if has_position:
        row["position"] = position
    if dst.column_exists("groups", "created_at"):
        row["created_at"] = utc_now()
    return dst.insert("groups", row)


def dst_attach_group(dst: MySQLConn, user_id: int, group_id: int) -> None:
    row = {"user_id": user_id, "group_id": group_id}
    if dst.column_exists("group_user", "created_at"):
        row["created_at"] = utc_now()
    dst.insert_ignore("group_user", row)


def dst_unique_ips_username(dst: MySQLConn, base: str, source_id: int) -> str:
    name = limit(base, 30)
    if not dst.fetchone("SELECT 1 FROM users WHERE LOWER(username)=%s", (name.lower(),)):
        return name
    suffix = f"_{source_id}"
    name2 = limit(base, max(0, 30 - len(suffix))) + suffix
    if dst.fetchone("SELECT 1 FROM users WHERE LOWER(username)=%s", (name2.lower(),)):
        raise RuntimeError(f"Deterministic IPS username {name2} is already in use.")
    return name2


_SUSPENDED_FOREVER = datetime(9999, 12, 31)


def dst_ips_user(dst: MySQLConn, username: str, email: str, password_hash: Optional[str],
                  joined_at: datetime, explicit_target_id: Optional[int],
                  suspended_until: Optional[datetime] = None,
                  nickname: Optional[str] = None,
                  last_seen_at: Optional[datetime] = None) -> int:
    """Port of Dst::ipsUser(): strict creation — an explicit mapping is the
    only permitted merge with an existing account; anything else colliding
    on email/username is a hard error telling the operator to add one."""
    email = email.strip().lower()
    if explicit_target_id is not None:
        if not dst.fetchone("SELECT 1 FROM users WHERE id=%s", (explicit_target_id,)):
            raise RuntimeError(f"Explicit target user {explicit_target_id} does not exist.")
        return int(explicit_target_id)
    if email and dst.fetchone("SELECT 1 FROM users WHERE LOWER(email)=%s", (email,)):
        raise RuntimeError(
            f"Unapproved target email collision for {email}. Add an explicit --user-mappings entry for this member."
        )
    if dst.fetchone("SELECT 1 FROM users WHERE LOWER(username)=%s", (username.lower(),)):
        raise RuntimeError(f"Target username collision for {username}.")
    row = {
        "username": username, "email": email, "is_email_confirmed": 1,
        "password": convert_password_hash(password_hash), "joined_at": joined_at,
    }
    if suspended_until is not None and dst.column_exists("users", "suspended_until"):
        row["suspended_until"] = suspended_until
    if last_seen_at is not None and dst.column_exists("users", "last_seen_at"):
        # Without this every migrated member looks like they have never once
        # logged in, which is wrong on its face and also skews Flarum's own
        # "active users" surfaces. IPS records it as `core_members.last_visit`
        # (populated for all 82 real members, spanning 2014 to the day the
        # backup was taken).
        row["last_seen_at"] = last_seen_at
    if nickname is not None and dst.column_exists("users", "nickname"):
        # flarum/nicknames' own column (`users.nickname`, VARCHAR(150) NULL,
        # added by its 2020_11_23 migration) — its NicknameDriver falls back
        # to `username` whenever this is NULL, and its validator applies no
        # character restriction of its own by default (only min/max length,
        # plus an optional admin-set regex), so an IPS display name goes in
        # verbatim, spaces and all.
        row["nickname"] = limit(nickname, 150)
    return dst.insert("users", row)


def dst_ips_tag(dst: MySQLConn, name: str, slug: str, desc: Optional[str], color: Optional[str],
                position: int, parent_id: Optional[int], merge_by_name: bool = False,
                claimed: Optional[set] = None, default_color: str = _DEFAULT_TAG_COLOR) -> int:
    name = limit(name, 100)
    existing = dst.fetchone("SELECT id FROM tags WHERE slug=%s", (slug,))
    if existing:
        # A previous run may have created this tag but crashed before the
        # local state checkpoint recorded the mapping — reuse rather than
        # failing so a re-run stays idempotent.
        return int(existing["id"])
    if merge_by_name:
        # --merge-tags-by-name: adopt (and refresh) a tag Flarum's own seed
        # data or a prior manual setup already created with this same name,
        # instead of creating a second, competing one -- the common real
        # case being Flarum's pre-seeded "General" tag colliding with a
        # source forum's own "General" category. Only ever claims a tag once
        # per run (via `claimed`) so two distinct source forums that happen
        # to share a name can't both be folded into the same target tag.
        match = dst.fetchone("SELECT id FROM tags WHERE LOWER(name)=LOWER(%s)", (name,))
        if match and int(match["id"]) not in (claimed or set()):
            target_id = int(match["id"])
            # Restricted like every forum tag created below: Flarum seeds its
            # "General" unrestricted, and an unrestricted tag falls back to the
            # global viewForum (Guests, by default) instead of the IPS grants.
            update = {"color": color_or_default(color, default_color), "is_restricted": 1}
            if desc:
                update["description"] = limit(strip_tags(desc), 700)
            if dst.column_exists("tags", "parent_id"):
                update["parent_id"] = parent_id
            dst.update("tags", update, "id=%s", (target_id,))
            return target_id
    row = {
        "name": name, "slug": slug,
        "description": limit(strip_tags(desc), 700) if desc else None,
        "color": color_or_default(color, default_color), "position": position,
        "is_restricted": 1, "is_hidden": 0, "discussion_count": 0,
    }
    if dst.column_exists("tags", "is_primary"):
        row["is_primary"] = 1
    if dst.column_exists("tags", "parent_id"):
        row["parent_id"] = parent_id
    return dst.insert("tags", row)


def dst_discussion(dst: MySQLConn, title: str, user_id: Optional[int], created_at: datetime,
                    sticky: bool = False, locked: bool = False, is_private: bool = False,
                    hidden_at: Optional[datetime] = None) -> int:
    title = limit(title.strip() or "Untitled", 200)
    row = {
        "title": title, "slug": slugify(title) or "discussion", "comment_count": 0,
        "participant_count": 0, "created_at": created_at, "user_id": user_id,
        "last_posted_at": created_at, "last_posted_user_id": user_id, "is_private": 1 if is_private else 0,
    }
    if is_private and dst.column_exists("discussions", "is_approved"):
        row["is_approved"] = 1
    if sticky and dst.column_exists("discussions", "is_sticky"):
        row["is_sticky"] = 1
    if locked and dst.column_exists("discussions", "is_locked"):
        row["is_locked"] = 1
    if hidden_at is not None and dst.column_exists("discussions", "hidden_at"):
        row["hidden_at"] = hidden_at
    return dst.insert("discussions", row)


def dst_attach_new_tags(dst: MySQLConn, relations: list[tuple[int, int]]) -> None:
    if not relations:
        return
    has_created_at = dst.column_exists("discussion_tag", "created_at")
    now = utc_now()
    seen: set[tuple[int, int]] = set()
    for discussion_id, tag_id in relations:
        key = (discussion_id, tag_id)
        if key in seen:
            continue
        seen.add(key)
        row = {"discussion_id": discussion_id, "tag_id": tag_id}
        if has_created_at:
            row["created_at"] = now
        dst.insert_ignore("discussion_tag", row)


def dst_parsed_post(dst: MySQLConn, discussion_id: int, number: int, user_id: Optional[int],
                     content: str, created_at: datetime) -> int:
    return dst.insert("posts", {
        "discussion_id": discussion_id, "number": number, "created_at": created_at,
        "user_id": user_id, "type": "comment", "content": content, "is_private": 0,
    })


def dst_finalize_discussion(dst: MySQLConn, discussion_id: int) -> None:
    # Matches Flarum's own definitions exactly (checked against
    # `Discussion::comments()`/`refreshCommentCount()`/`refreshLastPost()`/
    # `refreshParticipantCount()`): `comment_count` and the last-post
    # pointers count only *visible* comments (`hidden_at IS NULL`), while
    # `participant_count` deliberately does not filter on hidden. Only
    # relevant once --with-hidden-content is in play, but computing it the
    # same way unconditionally keeps a re-run's numbers stable either way.
    # `first_post_id` also stays unfiltered: Flarum never recomputes it, so a
    # discussion whose opening post is hidden keeps pointing at that post,
    # exactly as it would if the post were hidden natively.
    hidden_clause = " AND hidden_at IS NULL" if dst.column_exists("posts", "hidden_at") else ""
    agg = dst.fetchone(
        f"SELECT COUNT(*) c FROM posts WHERE discussion_id=%s AND type='comment'{hidden_clause}",
        (discussion_id,),
    )
    parts = dst.fetchone(
        "SELECT COUNT(DISTINCT user_id) parts FROM posts WHERE discussion_id=%s AND type='comment'",
        (discussion_id,),
    )
    first = dst.fetchone(
        "SELECT id FROM posts WHERE discussion_id=%s AND type='comment' ORDER BY number ASC, id ASC LIMIT 1",
        (discussion_id,),
    )
    last = dst.fetchone(
        f"SELECT id, number, user_id, created_at FROM posts WHERE discussion_id=%s AND type='comment'"
        f"{hidden_clause} ORDER BY number DESC, id DESC LIMIT 1",
        (discussion_id,),
    )
    if not last and hidden_clause:
        # No visible comment: a hidden IPS topic (its posts arrive hidden
        # too). Flarum never clears these pointers (refreshLastPost() only
        # sets them), so a natively hidden discussion keeps its last post.
        # Left NULL, core's read test (last_read_post_number >=
        # last_post_number) is never true, and every hidden discussion stays
        # unread forever for staff and its author (who can see their own hidden
        # discussion), flagging its forum unread (2026-11-06).
        last = dst.fetchone(
            "SELECT id, number, user_id, created_at FROM posts WHERE discussion_id=%s AND type='comment' "
            "ORDER BY number DESC, id DESC LIMIT 1",
            (discussion_id,),
        )
    if not first:
        return
    row = {
        "first_post_id": first["id"],
        "comment_count": int(agg["c"]) if agg else 0,
        "participant_count": int(parts["parts"]) if parts else 0,
    }
    if last:
        row.update({
            "last_post_id": last["id"], "last_post_number": last["number"],
            "last_posted_at": last["created_at"], "last_posted_user_id": last["user_id"],
        })
    dst.update("discussions", row, "id=%s", (discussion_id,))


def dst_recount_users(dst: MySQLConn, user_ids: list[int]) -> None:
    ids = sorted(set(int(u) for u in user_ids if u))
    for i in range(0, len(ids), 500):
        chunk = ids[i:i + 500]
        # Matches Flarum's own `User::refreshDiscussionCount()`/
        # `refreshCommentCount()`: both exclude private rows and both
        # deliberately *do* count hidden content, unlike the per-discussion
        # counters above. fof/byobu marks only the conversation private
        # (ModelPrivate on Discussion), never its posts, so PM messages count
        # towards comment_count here exactly as Flarum counts a member's new
        # ones; the conversations themselves stay out of discussion_count.
        dst.execute(
            f"UPDATE users SET "
            f"discussion_count = (SELECT COUNT(*) FROM discussions "
            f"                    WHERE discussions.user_id = users.id AND discussions.is_private = 0), "
            f"comment_count = (SELECT COUNT(*) FROM posts WHERE posts.user_id = users.id "
            f"                 AND posts.type = 'comment' AND posts.is_private = 0) "
            f"WHERE id IN ({sql_in(len(chunk))})",
            tuple(chunk),
        )


def dst_recount_tags(dst: MySQLConn, tag_ids: list[int]) -> None:
    ids = sorted(set(int(t) for t in tag_ids if t))
    if not ids or not dst.table_exists("tags"):
        return
    has_last_posted_at = dst.column_exists("tags", "last_posted_at")
    has_last_posted_discussion = dst.column_exists("tags", "last_posted_discussion_id")
    has_last_posted_user = dst.column_exists("tags", "last_posted_user_id")
    # `post_count` is added by fof/categories' own migration (checked
    # directly against its source), incremented/decremented from 0 by its
    # Posted/Hidden/Restored listeners going forward -- meaning it's
    # otherwise permanently 0 for every tag this script's raw-SQL insert
    # populates, the same class of gap `finalize_counts()` already exists to
    # close for core's own `discussion_count`/`comment_count`. Matches the
    # extension's own counting rule exactly, as of fof/categories 2.0.0
    # (checked against its `PostCount::refreshAll()` and its
    # `UpdateTagPostCount` listener's `contribution()`): the sum of
    # `discussions.comment_count` over the tag's discussions that are neither
    # private nor hidden. That listener only ever applies *deltas* to the
    # stored value from then on, so a starting value counted any other way
    # would stay wrong forever -- which is why this follows 2.0.0's rule
    # rather than beta.3's (per-post: comment-type, post not hidden, post and
    # discussion not private), which counted the posts of a hidden
    # discussion. Relies on `finalize_counts()` having already set every
    # discussion's `comment_count`. (Enabling fof/categories' own
    # `fof-categories.small-forum-optimized` setting sidesteps this
    # entirely by computing both counts live instead of trusting the stored
    # column -- fine for a forum this size, and recommended in
    # flarum-theme/README.md -- but backfilling here too means correct
    # counts either way, not just while that setting happens to be on.)
    has_post_count = dst.column_exists("tags", "post_count")
    has_hidden_at = dst.column_exists("discussions", "hidden_at")
    hidden_clause = "AND d.hidden_at IS NULL " if has_hidden_at else ""
    for tag_id in ids:
        # flarum/tags' UpdateTagMetadata counts only discussions that are neither private nor
        # hidden (hiding one subtracts it, restoring adds it back), and never makes a hidden or
        # private discussion a tag's last-posted one. Counting hidden ones here would show too
        # many, and the count would drift further each time a moderator restored one.
        last = dst.fetchone(
            "SELECT d.id, d.last_posted_at, d.last_posted_user_id FROM discussion_tag dt "
            "JOIN discussions d ON d.id = dt.discussion_id WHERE dt.tag_id=%s AND d.is_private=0 "
            + hidden_clause + "ORDER BY d.last_posted_at DESC, d.id DESC LIMIT 1",
            (tag_id,),
        )
        count = dst.count("SELECT COUNT(*) c FROM discussion_tag dt JOIN discussions d ON d.id = dt.discussion_id "
                          "WHERE dt.tag_id=%s AND d.is_private=0 " + hidden_clause, (tag_id,))
        row = {"discussion_count": count}
        if has_last_posted_at:
            row["last_posted_at"] = last["last_posted_at"] if last else None
        if has_last_posted_discussion:
            row["last_posted_discussion_id"] = last["id"] if last else None
        if has_last_posted_user:
            row["last_posted_user_id"] = last["last_posted_user_id"] if last else None
        if has_post_count:
            post_count = dst.count(
                "SELECT COALESCE(SUM(d.comment_count), 0) c FROM discussion_tag dt "
                "JOIN discussions d ON d.id = dt.discussion_id "
                "WHERE dt.tag_id=%s AND d.is_private=0 " + hidden_clause,
                (tag_id,),
            )
            row["post_count"] = post_count
        dst.update("tags", row, "id=%s", (tag_id,))


# ───────────────────────────── phase: groups ───────────────────────────────

# IPS's stock groups have fixed ids (applications/core/data/schema.json's
# core_groups inserts: 2 Guests, 3 Members, 4 Administrators, 6 Moderators,
# with core_moderators rows making 4 and 6 unrestricted moderators), and so do
# Flarum's (Group::GUEST_ID/MEMBER_ID/MODERATOR_ID, admin 1). Merging them
# instead of creating copies matters beyond the duplicate names: Flarum puts
# every confirmed user in Member (3) implicitly, so anyone registering after
# the migration only gets what Member grants, never what a copied "Members"
# group was given.
_IPS_TO_FLARUM_SYSTEM_GROUPS = {2: 2, 3: 3, 4: 1}
_IPS_MODERATORS_GROUP, _FLARUM_MOD_GROUP = 6, 4
_IPS_ADMIN_GROUP = 4


def ips_admin_rows(src: MySQLConn) -> Optional[dict[tuple[str, int], str]]:
    """IPS's administrators: core_admin_permission_rows, {("group"|"member", id): row_perm_cache},
    where '*' is full access and anything else a JSON list of what the admin may use. None when
    the table is missing (then group 4 is taken as the admin group, as IPS installs it)."""
    if not src.table_exists("core_admin_permission_rows"):
        return None
    return {(str(r["row_id_type"]), int(r["row_id"])): str(r["row_perm_cache"] or "")
            for r in src.fetchall("SELECT row_id, row_id_type, row_perm_cache FROM core_admin_permission_rows")}


def ips_admin_level(rows: Optional[dict[tuple[str, int], str]], member_id: int,
                    group_ids: list[int]) -> Optional[str]:
    """'full', 'restricted' or None, as Member::acpRestrictions() decides it: the member's own row
    is read first and settles it either way ('*' full, else restricted, even if a group of theirs
    has '*'); without one, any group row with '*' makes them a full admin, and any other group
    row a restricted one."""
    if rows is None:
        return "full" if _IPS_ADMIN_GROUP in group_ids else None
    own = rows.get(("member", member_id))
    if own is not None:
        return "full" if own == "*" else "restricted"
    perms = [rows[("group", g)] for g in group_ids if ("group", g) in rows]
    if not perms:
        return None
    return "full" if "*" in perms else "restricted"


def migrate_groups(src: MySQLConn, dst: MySQLConn, state: StateStore) -> dict[int, int]:
    phase = "groups"
    rows = src.fetchall("SELECT g_id, prefix FROM core_groups ORDER BY g_id")
    if state.phase_is_done(phase):
        return map_many_int(state, "group", [int(r["g_id"]) for r in rows])
    labels = group_words(src, [int(r["g_id"]) for r in rows])
    system_groups = dict(_IPS_TO_FLARUM_SYSTEM_GROUPS)
    # Group 4 is IPS's stock Administrators group, but IPS decides who is an admin from
    # core_admin_permission_rows. Merge it into Flarum's Admin only while that still gives it
    # full access; otherwise it's an ordinary group, and the memberships phase puts the real
    # full admins into Admin one by one.
    admin_rows = ips_admin_rows(src)
    if admin_rows is not None and admin_rows.get(("group", _IPS_ADMIN_GROUP)) != "*":
        del system_groups[_IPS_ADMIN_GROUP]
        state.diagnostic(phase, "warning", "ips_admin_group_not_admin",
                          f"IPS group {_IPS_ADMIN_GROUP} (normally Administrators) has "
                          + ("restricted" if ("group", _IPS_ADMIN_GROUP) in admin_rows else "no")
                          + " admin access here, so it was imported as an ordinary group rather than "
                          "merged into Flarum's Admin group.", "group", _IPS_ADMIN_GROUP)
    # Flarum's Mod group means "moderates everything, site-wide". IPS lets any
    # group (or single member) be a moderator, optionally restricted to some
    # forums, so group 6 is merged only while it is still exactly the stock
    # unrestricted moderator group (core_moderators perms '*'). Anything else
    # -- 6 restricted to some forums, repurposed, or another group made a
    # moderator -- stays a group of its own with tag-scoped grants
    # (add_moderator_grants()), never inheriting Mod's site-wide defaults.
    mod_row = src.fetchone("SELECT perms FROM core_moderators WHERE type='g' AND id=%s",
                           (_IPS_MODERATORS_GROUP,))
    if mod_row and (mod_row.get("perms") or "").strip() == "*" \
            and dst.fetchone("SELECT 1 FROM `groups` WHERE id=%s", (_FLARUM_MOD_GROUP,)):
        system_groups[_IPS_MODERATORS_GROUP] = _FLARUM_MOD_GROUP
    else:
        state.diagnostic(phase, "info", "ips_moderators_group_not_merged",
                          f"IPS group {_IPS_MODERATORS_GROUP} is not the stock unrestricted moderator group "
                          f"here, so it was imported as its own group rather than merged into Flarum's Mod.",
                          "group", _IPS_MODERATORS_GROUP)
    group_map: dict[int, int] = {}
    for g in rows:
        source_id = int(g["g_id"])
        cached = state.get_map("group", source_id)
        if cached is not None:
            group_map[source_id] = cached
            continue
        if source_id in system_groups:
            target_id = system_groups[source_id]
        else:
            label = (labels.get(source_id) or f"IPS Group {source_id}").strip()
            target_id = dst_group(dst, label, label, group_color_from_prefix(g.get("prefix")), source_id)
        state.put_map("group", source_id, target_id)
        group_map[source_id] = target_id
    checkpoint(dst, state)
    state.mark_phase_done(phase)
    log(f"[{phase}] done: {len(group_map)} groups")
    return group_map


# ───────────────────────────── phase: users ────────────────────────────────

def flarum_extension_enabled(dst: MySQLConn, extension_id: str) -> bool:
    """Flarum keeps its enabled-extension list as a JSON array in the
    `settings` row `extensions_enabled` (checked against
    `ExtensionManager::getEnabled()`), not in a table of its own."""
    if not dst.table_exists("settings"):
        return False
    row = dst.fetchone("SELECT value FROM settings WHERE `key`=%s", ("extensions_enabled",))
    if not row or not row.get("value"):
        return False
    try:
        return extension_id in (json.loads(row["value"]) or [])
    except (ValueError, TypeError):
        return False


def dst_set_extension_enabled(dst: MySQLConn, extension_id: str, enabled: bool) -> bool:
    """Add or remove an extension in Flarum's `extensions_enabled` list, as the admin panel's
    switch does (ExtensionManager::enable()/disable() update that row; the extension's
    migrations and tables stay either way). Returns whether the list changed. Its forum
    JavaScript only follows after `php flarum cache:clear`."""
    row = dst.fetchone("SELECT value FROM settings WHERE `key`=%s", ("extensions_enabled",))
    try:
        current = list(json.loads(row["value"]) or []) if row and row.get("value") else []
    except (ValueError, TypeError):
        current = []
    if (extension_id in current) == enabled:
        return False
    current = current + [extension_id] if enabled else [e for e in current if e != extension_id]
    dst_set_setting(dst, "extensions_enabled", json.dumps(current))
    return True


def dst_set_setting(dst: MySQLConn, key: str, value: str) -> None:
    """Upsert one row in Flarum's `settings` table (`key` is its primary key,
    per core's original create-config migration)."""
    if dst.fetchone("SELECT 1 FROM settings WHERE `key`=%s", (key,)):
        dst.update("settings", {"value": value}, "`key`=%s", (key,))
    else:
        dst.insert("settings", {"key": key, "value": value})


def migrate_users(src: MySQLConn, dst: MySQLConn, state: StateStore, explicit_mappings: dict[int, int],
                   with_nicknames: bool = False) -> dict[int, int]:
    phase = "users"
    nickname_column = with_nicknames and dst.column_exists("users", "nickname")
    if with_nicknames and not nickname_column:
        warn("--with-nicknames: the target has no `users.nickname` column — enable flarum/nicknames "
             "first (`php flarum extension:enable flarum-nicknames`; the package itself already ships "
             "with the flarum/flarum skeleton), then re-run. Original display names will not be "
             "preserved.")
    if nickname_column and dst.table_exists("settings"):
        # Enabling flarum/nicknames adds the column but leaves Flarum showing
        # `username` until `display_name_driver` is switched over -- so
        # without this, --with-nicknames stores every original name and
        # nothing ever displays them. Set here rather than leaving it to a
        # documented follow-up SQL/admin step: it's the entire point of the
        # flag, it's the same `settings` upsert migrate_favicon() already
        # does, and it works identically on every deployment path instead of
        # being one more thing to get right in a shell script.
        dst_set_setting(dst, "display_name_driver", "nickname")
    total = src.count("SELECT COUNT(*) c FROM core_members WHERE member_id > 0")
    log(f"[{phase}] {total} source members")
    if state.phase_is_done(phase):
        ids = [int(r["member_id"]) for r in src.fetchall("SELECT member_id FROM core_members WHERE member_id > 0")]
        return map_many_int(state, "user", ids)

    # Groups that can view the board. IPS's Member::isBanned() also counts a member as banned
    # when no group of theirs (primary or secondary: the merge takes the highest value) has
    # g_view_board -- the usual "Banned" group. A primary group that no longer exists falls back
    # to the default member group, as Member::get_group() does.
    view_board: Optional[dict[int, bool]] = None
    if src.column_exists("core_groups", "g_view_board"):
        view_board = {int(g["g_id"]): bool(intval_default(g.get("g_view_board"), 0))
                      for g in src.fetchall("SELECT g_id, g_view_board FROM core_groups")}

    def group_banned(u: dict) -> bool:
        if view_board is None:
            return False
        primary = intval_default(u.get("member_group_id"), 0)
        groups = [primary if primary in view_board else 3]
        groups += [int(g) for g in str(u.get("mgroup_others") or "").split(",")
                   if g.strip().isdigit() and int(g) in view_board]
        return not any(view_board.get(g, False) for g in groups)

    user_map: dict[int, int] = {}
    conn = src.new_streaming_cursor()
    imported = skipped = 0
    try:
        with conn.cursor() as cur:
            cur.execute(
                "SELECT member_id, name, email, members_pass_hash, joined, temp_ban, last_visit, "
                "member_group_id, mgroup_others FROM core_members "
                "WHERE member_id > 0 ORDER BY member_id"
            )
            for u in cur:
                source_id = int(u["member_id"])
                cached = state.get_map("user", source_id)
                if cached is not None:
                    user_map[source_id] = cached
                    imported += 1
                    continue
                email = (u.get("email") or "").strip()
                explicit_target = explicit_mappings.get(source_id)
                if explicit_target is None and (email == "" or not EMAIL_RE.match(email)):
                    state.diagnostic(phase, "warning", "ips_user_invalid_email",
                                      "Skipped IPS member with an invalid email address.", "user", source_id)
                    skipped += 1
                    continue
                source_name = (u.get("name") or "").strip()
                base = normalize_username(u.get("name"), source_id)
                username = base if explicit_target is not None else dst_unique_ips_username(dst, base, source_id)
                nickname = None
                if explicit_target is None and username != source_name:
                    if nickname_column and source_name:
                        nickname = source_name
                    state.diagnostic(phase, "info", "ips_username_normalized",
                                      f"Normalized IPS username {source_name!r} to {username!r}"
                                      + (" (original preserved as the display nickname)." if nickname
                                         else " — Flarum usernames allow only letters, digits, _ and -."),
                                      "user", source_id,
                                      context={"source_name": source_name, "username": username,
                                               "nickname_preserved": bool(nickname)})
                joined_at = to_datetime(u.get("joined"))
                # temp_ban: IPS's suspension marker -- 0 not banned, -1
                # permanently banned, a positive value the unix timestamp the
                # ban lifts at. flarum/suspend has no distinct "forever"
                # concept, only a suspended_until timestamp checked against
                # now(), so a permanent ban maps to a far-future sentinel.
                # An already-lapsed temp ban isn't worth carrying over.
                temp_ban = intval_default(u.get("temp_ban"), 0)
                suspended_until = None
                if temp_ban == -1:
                    suspended_until = _SUSPENDED_FOREVER
                elif temp_ban > 0:
                    candidate = to_datetime(temp_ban)
                    if candidate > utc_now():
                        suspended_until = candidate
                if suspended_until is None and group_banned(u):
                    suspended_until = _SUSPENDED_FOREVER
                    state.diagnostic(phase, "warning", "ips_member_group_banned",
                                      f"IPS member {source_name!r} is in no group that can view the "
                                      "board (IPS treats that as banned), so they were suspended "
                                      "indefinitely.", "user", source_id,
                                      context={"member_group_id": u.get("member_group_id"),
                                               "mgroup_others": u.get("mgroup_others")})
                last_visit = intval_default(u.get("last_visit"), 0)
                target_id = dst_ips_user(dst, username, email, u.get("members_pass_hash"), joined_at,
                                          explicit_target, suspended_until, nickname,
                                          to_datetime(last_visit) if last_visit > 0 else None)
                state.put_map("user", source_id, target_id)
                user_map[source_id] = target_id
                imported += 1
                if imported % 1000 == 0:
                    checkpoint(dst, state)
                    log(f"[{phase}] {imported}/{total} users...")
    finally:
        conn.close()
    checkpoint(dst, state)
    state.mark_phase_done(phase)
    log(f"[{phase}] done: {imported} imported/mapped, {skipped} skipped")
    return user_map


def member_group_ids(member: dict) -> list[int]:
    ids = [int(member["member_group_id"])]
    others = str(member.get("mgroup_others") or "").strip()
    if others:
        for part in re.split(r"\s*,\s*", others):
            if part.isdigit():
                ids.append(int(part))
    seen: set[int] = set()
    out: list[int] = []
    for i in ids:
        if i > 0 and i not in seen:
            seen.add(i)
            out.append(i)
    return out


def migrate_memberships(src: MySQLConn, state: StateStore, dst: MySQLConn,
                         group_map: dict[int, int], user_map: dict[int, int]) -> None:
    """Group memberships, plus Flarum's Admin group for exactly the members IPS gives full admin
    access (ips_admin_level()). Flarum has no restricted admins, so IPS's restricted ones are left
    out of Admin with a warning (fail closed)."""
    phase = "memberships"
    if state.phase_is_done(phase):
        return
    admin_rows = ips_admin_rows(src)
    # Users already in Admin before this phase: the installer's account, typically, which
    # --user-mappings can put an IPS member onto.
    flarum_admins = {int(r["user_id"]) for r in dst.fetchall("SELECT user_id FROM group_user WHERE group_id=1")}
    conn = src.new_streaming_cursor()
    relations = 0
    try:
        with conn.cursor() as cur:
            cur.execute(
                "SELECT member_id, member_group_id, mgroup_others FROM core_members "
                "WHERE member_id > 0 ORDER BY member_id"
            )
            for member in cur:
                source_id = int(member["member_id"])
                user_id = user_map.get(source_id)
                if not user_id:
                    continue
                source_groups = member_group_ids(member)
                level = ips_admin_level(admin_rows, source_id, source_groups)
                if level != "full" and user_id in flarum_admins:
                    state.diagnostic(phase, "warning", "ips_mapped_user_admin_kept",
                                      "IPS member isn't a full administrator, but was mapped onto a Flarum user "
                                      "who already is one (--user-mappings); that Flarum account stays an admin.",
                                      "user", source_id, user_id)
                if level == "restricted":
                    state.diagnostic(phase, "warning", "ips_admin_restricted_not_admin",
                                      "IPS member is a restricted administrator; Flarum's admins can't be "
                                      "restricted, so they are not in Flarum's Admin group.", "user", source_id,
                                      user_id)
                elif level == "full" and not any(group_map.get(g) == 1 for g in source_groups):
                    dst_attach_group(dst, user_id, 1)
                    relations += 1
                    state.diagnostic(phase, "info", "ips_admin_added",
                                      "IPS member is a full administrator other than through IPS group "
                                      f"{_IPS_ADMIN_GROUP}; added to Flarum's Admin group.", "user", source_id,
                                      user_id)
                for source_group_id in source_groups:
                    target_group_id = group_map.get(source_group_id)
                    if not target_group_id:
                        state.diagnostic(phase, "warning", "ips_membership_group_unmapped",
                                          "Skipped membership in an unmapped IPS group.", "user", source_id,
                                          user_id, {"group_id": source_group_id})
                        continue
                    if target_group_id == 3:
                        continue  # Flarum's Member group is implicit for every confirmed user
                    if target_group_id == 1 and level != "full":
                        continue  # their own restricted admin row overrides the group's (ips_admin_level())
                    dst_attach_group(dst, user_id, target_group_id)
                    relations += 1
                    if relations % 1000 == 0:
                        checkpoint(dst, state)
    finally:
        conn.close()
    checkpoint(dst, state)
    state.mark_phase_done(phase)
    log(f"[{phase}] done: {relations} memberships")


# ───────────────────────────── phase: member moderators ────────────────────
#
# IPS can make a single member a moderator (core_moderators type='m', id =
# member_id), not just a group. Flarum grants permissions to groups only, so
# --with-member-moderators gives each such member a hidden group of their own
# ("Moderator: <username>") holding that row's abilities. Hidden, so it adds no
# badge. Without the flag they're reported and left out.

def migrate_member_moderators(src: MySQLConn, dst: MySQLConn, state: StateStore, user_map: dict[int, int],
                              enabled: bool) -> dict[int, int]:
    """Returns {IPS member id: target group id} for each per-member moderator given a group."""
    phase = "member_moderators"
    rows = src.fetchall("SELECT id, perms FROM core_moderators WHERE type='m' ORDER BY id")
    if state.phase_is_done(phase):
        return map_many_int(state, "member-moderator", [int(r["id"]) for r in rows])
    groups: dict[int, int] = {}
    for row in rows:
        source_id = int(row["id"])
        user_id = user_map.get(source_id)
        if not enabled:
            state.diagnostic(phase, "warning", "ips_member_moderator_skipped",
                             "IPS member is a moderator in their own right (not through a group); not "
                             "migrated without --with-member-moderators.", "user", source_id, user_id)
            continue
        if not user_id:
            state.diagnostic(phase, "warning", "ips_member_moderator_unmapped",
                             "Skipped an IPS per-member moderator whose member was not migrated.",
                             "user", source_id)
            continue
        cached = state.get_map("member-moderator", source_id)
        if cached is not None:
            groups[source_id] = cached
            continue
        if dst.fetchone("SELECT 1 FROM group_user WHERE user_id=%s AND group_id=1", (user_id,)):
            state.diagnostic(phase, "info", "ips_member_moderator_is_admin",
                             "IPS per-member moderator is a Flarum admin already; no group needed.",
                             "user", source_id, user_id)
            continue
        user = dst.fetchone("SELECT username FROM users WHERE id=%s", (user_id,))
        name = f"Moderator: {(user or {}).get('username') or source_id}"
        # Position, where the column exists, is only dst_group()'s idempotency key; negative
        # keeps it clear of the IPS group ids used there.
        target_group_id = dst_group(dst, name, name, None, -source_id)
        dst.update("groups", {"is_hidden": 1}, "id=%s", (target_group_id,))
        dst_attach_group(dst, user_id, target_group_id)
        state.put_map("member-moderator", source_id, target_group_id)
        groups[source_id] = target_group_id
        state.diagnostic(phase, "info", "ips_member_moderator_group",
                         f"IPS per-member moderator given the hidden group '{name}' for their moderator "
                         f"permissions.", "user", source_id, user_id, {"group": target_group_id})
    checkpoint(dst, state)
    state.mark_phase_done(phase)
    if rows:
        log(f"[{phase}] done: {len(groups)} of {len(rows)} per-member moderators given a group")
    return groups


def ips_moderator_rows(src: MySQLConn, group_map: dict[int, int],
                       member_mod_groups: Optional[dict[int, int]] = None) -> list[dict]:
    """Every core_moderators row that has a migrated Flarum group to grant to:
    group moderators (except one merged into Flarum's Admin, which needs no grants) and
    per-member ones given a group by --with-member-moderators. Each is
    {"type": "g"|"m", "id": IPS id, "group": target group id, "perms": raw perms}."""
    out = []
    for mod in src.fetchall("SELECT type, id, perms FROM core_moderators ORDER BY type, id"):
        source_id = int(mod["id"])
        kind = str(mod.get("type") or "")
        if kind == "g":
            target = group_map.get(source_id)
            if target == 1:
                target = None
        elif kind == "m":
            target = (member_mod_groups or {}).get(source_id)
        else:
            target = None
        if target:
            out.append({"type": kind, "id": source_id, "group": target, "perms": mod.get("perms")})
    return out


# ───────────────────────────── phase: tags (forums) ────────────────────────

def is_redirect_forum(forum: dict) -> bool:
    return intval_default(forum.get("redirect_on"), 0) == 1 and (forum.get("redirect_url") or "").strip() != ""


def ordered_forums(forums: dict[int, dict]) -> tuple[list[int], dict[int, int], dict[int, int]]:
    """Port of InvisionImporter::orderedForums(): a stable, cycle-checked
    depth-first walk of the forum tree, giving each forum a (root_id,
    position-within-its-root-tree) pair used to build tags in a sane order."""
    children: dict[int, list[dict]] = {}
    for forum in forums.values():
        parent_id = intval_default(forum.get("parent_id"), -1)
        if parent_id > 0 and parent_id not in forums:
            raise RuntimeError(f"IPS forum {forum['id']} has missing parent {parent_id}.")
        children.setdefault(parent_id, []).append(forum)
    for siblings in children.values():
        siblings.sort(key=lambda f: (intval_default(f.get("position"), 0), int(f["id"])))

    order: list[int] = []
    roots: dict[int, int] = {}
    positions: dict[int, int] = {}
    root_counts: dict[int, int] = {}

    def walk(forum: dict, root_id: int, trail: frozenset) -> None:
        fid = int(forum["id"])
        if fid in trail:
            raise RuntimeError(f"IPS forum hierarchy contains a cycle at forum {fid}.")
        trail = trail | {fid}
        order.append(fid)
        roots[fid] = root_id
        root_counts[root_id] = root_counts.get(root_id, 0) + 1
        positions[fid] = root_counts[root_id] - 1
        for child in children.get(fid, []):
            walk(child, root_id, trail)

    for index, root in enumerate(children.get(-1, [])):
        walk(root, int(root["id"]), frozenset())
        positions[int(root["id"])] = index

    if len(order) != len(forums):
        raise RuntimeError("IPS forum hierarchy contains a cycle or has no top-level root.")
    return order, roots, positions


def single_forum_categories(forums: dict[int, dict], roots: dict[int, int],
                            names: dict[int, str]) -> dict[int, int]:
    """--merge-single-forum-categories: {forum id: category id} for each top-level
    category (sub_can_post=0) holding exactly one forum (redirects aside) with the
    same name, e.g. a "Staff" category whose only forum is "Staff". As tags those
    come out as a parent and a child of one name: two columns in the admin
    Permissions grid, two sidebar entries and two labels on every discussion,
    since a discussion carries its forum's and its category's tag. Merged, the
    category's tag stands for both. A category whose one forum has another name
    is kept as it is."""
    merged: dict[int, int] = {}
    for root_id, root in forums.items():
        if roots.get(root_id) != root_id or is_redirect_forum(root) \
                or intval_default(root.get("sub_can_post"), 1) != 0:
            continue
        tree = [fid for fid, r in roots.items()
                if r == root_id and fid != root_id and not is_redirect_forum(forums[fid])]
        if len(tree) != 1:
            continue
        child_id = tree[0]
        if (names.get(root_id) or "").strip().casefold() == (names.get(child_id) or "").strip().casefold() != "":
            merged[child_id] = root_id
    return merged


def merged_category_ids(tag_map: dict[int, int], roots: dict[int, int]) -> set[int]:
    """The categories merged with their only forum (single_forum_categories()):
    those sharing their tag with a forum in their tree. Read from the tag map, so
    it holds on a resumed run too. Their tag is the forum's, so permissions and
    moderator grants come from the forum alone, as the category held no topics."""
    return {roots[fid] for fid, tag_id in tag_map.items()
            if fid in roots and roots[fid] != fid and tag_map.get(roots[fid]) == tag_id}


def migrate_tags(src: MySQLConn, dst: MySQLConn, state: StateStore, merge_tags_by_name: bool = False,
                  default_tag_color: str = _DEFAULT_TAG_COLOR, merge_single_forum_categories: bool = False):
    phase = "tags"
    forum_rows = src.fetchall("SELECT * FROM forums_forums ORDER BY id")
    forums = {int(f["id"]): f for f in forum_rows}
    order, roots, positions = ordered_forums(forums)

    if state.phase_is_done(phase):
        tag_map = map_many_int(state, "tag", list(forums.keys()))
        return tag_map, roots, positions, forums, order

    names, descs = forum_words(src, list(forums.keys()))
    merged = single_forum_categories(forums, roots, names) if merge_single_forum_categories else {}
    merged_into = {root_id: child_id for child_id, root_id in merged.items()}
    tag_map: dict[int, int] = {}
    claimed_existing: set[int] = set()
    for source_id in order:
        forum = forums[source_id]
        cached = state.get_map("tag", source_id)
        if cached is not None:
            tag_map[source_id] = cached
            claimed_existing.add(cached)
            continue
        if source_id in merged and tag_map.get(merged[source_id]):
            target_id = tag_map[merged[source_id]]
            state.put_map("tag", source_id, target_id)
            tag_map[source_id] = target_id
            state.diagnostic(phase, "info", "ips_single_forum_category_merged",
                              f"Merged forum {names.get(source_id) or source_id} into its category of the same "
                              f"name, its only forum (--merge-single-forum-categories): one tag for both.",
                              "tag", source_id, target_id, context={"category": merged[source_id]})
            continue
        if is_redirect_forum(forum):
            state.diagnostic(phase, "info", "ips_forum_redirect_excluded",
                              "Excluded redirect-only IPS forum.", "tag", source_id)
            continue
        root_id = roots[source_id]
        parent_id = None if root_id == source_id else tag_map.get(root_id)
        if root_id != source_id and parent_id is None:
            raise RuntimeError(f"IPS forum {source_id} has no importable top-level root.")
        name_seo = (forum.get("name_seo") or "").strip()
        name = names.get(source_id) or (headline(name_seo) if name_seo else f"Forum {source_id}")
        slug = tag_slug(name, source_id)
        desc, color = descs.get(source_id), forum.get("feature_color")
        if source_id in merged_into:
            # The merged tag shows the forum's description and colour when the
            # category has none of its own.
            child = merged_into[source_id]
            desc = desc or descs.get(child)
            color = color or forums[child].get("feature_color")
        target_id = dst_ips_tag(dst, name, slug, desc, color,
                                 positions[source_id], parent_id, merge_tags_by_name, claimed_existing,
                                 default_tag_color)
        state.put_map("tag", source_id, target_id)
        tag_map[source_id] = target_id
        claimed_existing.add(target_id)
    checkpoint(dst, state)
    state.mark_phase_done(phase)
    log(f"[{phase}] done: {len(set(tag_map.values()))} tags"
        + (f" ({len(merged)} single-forum categories merged)" if merged else ""))
    return tag_map, roots, positions, forums, order


# ───────────────────────────── phase: permissions ──────────────────────────

def forum_ancestors(forum_id: int, forums: dict[int, dict]) -> list[int]:
    ids: list[int] = []
    seen: set[int] = set()
    while forum_id > 0 and forum_id in forums:
        if forum_id in seen:
            raise RuntimeError(f"IPS forum hierarchy contains a cycle at forum {forum_id}.")
        seen.add(forum_id)
        ids.append(forum_id)
        forum_id = intval_default(forums[forum_id].get("parent_id"), -1)
    return ids


def permission_allows(permission: Optional[str], group_id: int) -> bool:
    permission = (permission or "").strip()
    if permission == "*":
        return True
    if permission == "":
        return False
    ids = []
    for part in re.split(r"\s*,\s*", permission):
        part = part.strip()
        if part.lstrip("-").isdigit():
            ids.append(int(part))
    return group_id in ids


def can_see_forum(group_id: int, forum_id: int, forums: dict, permissions: dict, groups: dict) -> bool:
    g = groups.get(group_id)
    if not g or intval_default(g.get("g_view_board"), 0) != 1:
        return False
    for ancestor_id in forum_ancestors(forum_id, forums):
        row = permissions.get(ancestor_id)
        if not row or not permission_allows(row.get("perm_view"), group_id):
            return False
    return True


def can_read_forum(group_id: int, forum_id: int, forums: dict, permissions: dict, groups: dict) -> bool:
    if not can_see_forum(group_id, forum_id, forums, permissions, groups):
        return False
    row = permissions.get(forum_id)
    return bool(row) and permission_allows(row.get("perm_2"), group_id)


_MODERATOR_ABILITY_MAP = {
    "can_edit_topic": "discussion.rename",
    "can_pin_topic": "discussion.sticky",
    "can_lock_topic": "discussion.lock",
    "can_edit_post": "discussion.editPosts",
    "can_hide_topic": "discussion.hide",
    "can_hide_post": "discussion.hidePosts",
    "can_move_topic": "discussion.tag",
}


def add_moderator_grants(src: MySQLConn, state: StateStore, phase: str, group_map: dict[int, int],
                          tag_map: dict[int, int], roots: dict[int, int], grants: dict[int, set[str]],
                          member_mod_groups: Optional[dict[int, int]] = None) -> None:
    all_tag_ids = set(tag_map.values())
    merged = merged_category_ids(tag_map, roots)
    for mod in ips_moderator_rows(src, group_map, member_mod_groups):
        source_group_id = mod["id"]
        target_group_id = mod["group"]
        entity = "group" if mod["type"] == "g" else "user"
        who = f"IPS group {source_group_id}" if mod["type"] == "g" else f"IPS member {source_group_id}"
        if (mod.get("perms") or "").strip() == "*":
            # IPS's convention for a sitewide super-moderator: this is not a
            # missing/corrupt per-forum breakdown to read -- there deliberately
            # isn't one, because '*' already means "every ability, every
            # forum". Grant every ability this script models directly on
            # every migrated tag, matching that meaning, rather than
            # deferring it as if the data were unreadable.
            for tag_id in all_tag_ids:
                for target_ability in _MODERATOR_ABILITY_MAP.values():
                    grants.setdefault(target_group_id, set()).add(f"tag{tag_id}.{target_ability}")
            # IPS's report centre is one site-wide moderator permission (can_view_reports); Flarum's
            # discussion.viewFlags is global too. Only ever added, never removed: Flarum gives it
            # to its own Moderator group by default.
            grants.setdefault(target_group_id, set()).add("discussion.viewFlags")
            # Warnings likewise: IPS's mod_see_warn / mod_can_warn -> fof/moderator-warnings'.
            grants.setdefault(target_group_id, set()).update({"user.viewWarnings", "user.manageWarnings"})
            abilities = sorted(set(_MODERATOR_ABILITY_MAP.values()))
            state.diagnostic(phase, "info", "ips_moderator_wildcard_expanded",
                              f"{who} is a sitewide moderator (perms='*'); granted it "
                              f"{len(abilities)} per-tag moderation abilities "
                              f"({', '.join(abilities)}) across all {len(all_tag_ids)} migrated tags. "
                              f"These are tag-scoped moderation permissions only — no admin access.",
                              entity, source_group_id,
                              context={"target_group": target_group_id, "tags": len(all_tag_ids),
                                       "abilities": abilities})
            continue
        perms = decode_structured(mod.get("perms"))
        if not isinstance(perms, dict):
            state.diagnostic(phase, "warning", "ips_moderator_permissions_invalid",
                              "Deferred invalid IPS moderator permissions.", entity, source_group_id)
            continue
        # IPS (Content::modPermission(), Node\Model::modPermission()): an ability holds in a forum
        # when the global `can_<type>_content` key is set, or when `can_<type>_topic|post` is
        # set and the forum is in `forums` -- -1 for every forum, otherwise an array checked
        # with in_array(), i.e. by value (the ACP stores {"<id>": <id>, ...}).
        forums_perm = perms.get("forums")
        all_forums = str(forums_perm).strip() == "-1"
        forum_ids: set[int] = set()
        if isinstance(forums_perm, (dict, list)):
            for v in (forums_perm.values() if isinstance(forums_perm, dict) else forums_perm):
                try:
                    forum_ids.add(int(v))
                except (TypeError, ValueError):
                    pass
        if all_forums:
            forum_ids = set(tag_map)
        if perms.get("can_view_reports"):
            grants.setdefault(target_group_id, set()).add("discussion.viewFlags")
        if perms.get("mod_see_warn"):
            grants.setdefault(target_group_id, set()).add("user.viewWarnings")
            if perms.get("mod_can_warn"):
                grants.setdefault(target_group_id, set()).add("user.manageWarnings")
        for source_ability, target_ability in _MODERATOR_ABILITY_MAP.items():
            content_key = re.sub(r"_(?:topic|post)$", "_content", source_ability)
            if perms.get(content_key):
                targets = all_tag_ids
            elif perms.get(source_ability):
                targets = set()
                for forum_id in forum_ids - merged:
                    tag_id = tag_map.get(forum_id)
                    root_tag_id = tag_map.get(roots.get(forum_id, -1))
                    if tag_id and root_tag_id:
                        targets.update((tag_id, root_tag_id))
            else:
                continue
            for tag_id in targets:
                grants.setdefault(target_group_id, set()).add(f"tag{tag_id}.{target_ability}")
        state.diagnostic(phase, "info", "ips_moderator_permissions_mapped",
                          "Mapped supported IPS moderator capabilities; unsupported capabilities remain deferred.",
                          entity, source_group_id)


def closable_forums(src: MySQLConn, state: StateStore, phase: str, forums: dict[int, dict],
                    tag_map: dict[int, int], roots: dict[int, int], applies, ignored_code: str,
                    setting: str) -> list[tuple[int, int]]:
    """The forums an IPS access setting closes in Flarum, as (forum id, topic count): those the
    `applies` test picks that have a tag of their own. Merged categories go by their forum, club
    forums are closed already (their permissions don't parse), and a category with no topics is
    left alone with an info diagnostic: the setting has nothing to hide there, and taking its tag
    away would hide the forums under it."""
    out = []
    for fid, forum in forums.items():
        if not applies(forum) or intval_default(forum.get("club_id"), 0) \
                or not tag_map.get(fid) or fid in merged_category_ids(tag_map, roots):
            continue
        topics = src.count("SELECT COUNT(*) c FROM forums_topics WHERE forum_id=%s", (fid,))
        if intval_default(forum.get("sub_can_post"), 1) == 0 and not topics:
            state.diagnostic(phase, "info", ignored_code,
                              f"IPS category {fid} has {setting} but holds no topics, so it changes "
                              f"nothing; its permissions were migrated as usual.", "forum", fid)
            continue
        out.append((fid, topics))
    return out


def strip_tag_grants(grants: dict[int, set[str]], tag_id: int, keep: set[int]) -> list[int]:
    """Remove every grant on one tag from every group but Admins and `keep`; returns the groups
    that lost something."""
    prefix = f"tag{tag_id}."
    stripped = []
    for target_group_id, held in grants.items():
        if target_group_id in keep or target_group_id == 1:
            continue
        gone = {p for p in held if p.startswith(prefix)}
        if gone:
            held -= gone
            stripped.append(target_group_id)
    return sorted(stripped)


def restrict_password_forums(src: MySQLConn, state: StateStore, phase: str, forums: dict[int, dict],
                             group_map: dict[int, int], tag_map: dict[int, int], roots: dict[int, int],
                             grants: dict[int, set[str]]) -> None:
    """A password-protected IPS forum (forums_forums.password set) lets a group read or post only
    when it is in password_override, or the member has entered the password (a cookie): see
    Forum::can() and loggedInMemberHasPasswordAccess(). Flarum has no forum passwords, so fail
    closed: only Admins and the override groups keep the forum's tag grants. Members who knew the
    password lose access; the warning says so."""
    restricted = closable_forums(src, state, phase, forums, tag_map, roots,
                                 lambda f: f.get("password") is not None,
                                 "ips_password_category_ignored", "a password")
    for fid, topics in restricted:
        override = set()
        for part in str(forums[fid].get("password_override") or "").split(","):
            if part.strip().isdigit() and int(part) in group_map:
                override.add(group_map[int(part)])
        stripped = strip_tag_grants(grants, tag_map[fid], override)
        kept = sorted(override - {1})
        state.diagnostic(phase, "warning", "ips_password_forum_restricted",
                          f"IPS forum {fid} ({topics} topics) is password-protected, which Flarum can't do. "
                          f"Its tag is now limited to Admins"
                          + (f" and Flarum group(s) {kept}, which IPS let in without the password" if kept else "")
                          + f"; {len(stripped)} other group(s) lost access, including members who knew the "
                          f"password. Grant access by hand where wanted.",
                          "forum", fid, tag_map[fid],
                          context={"kept_groups": kept, "stripped_groups": stripped, "topics": topics})


def restrict_author_only_forums(src: MySQLConn, state: StateStore, phase: str, forums: dict[int, dict],
                                group_map: dict[int, int], tag_map: dict[int, int], roots: dict[int, int],
                                grants: dict[int, set[str]],
                                member_mod_groups: Optional[dict[int, int]] = None) -> None:
    """IPS's "Users can see topics posted by other users?" off (forums_forums.can_view_others=0):
    members see only the topics they started, and only moderators whose permissions include
    "Can view all topics" (can_read_all_topics) for that forum, or '*', see the rest
    (Forum::memberCanAccessOthersTopics(), Topic::getItemsWithPermissionWhere()). Flarum has no
    per-author visibility, so fail closed: every group other than those moderators loses all of
    the forum's tag grants, which leaves its discussions to Admins and those moderators. Starters
    lose sight of their own topics there; the warning says so. A category that holds no topics
    is left alone: the setting does nothing in IPS without topics, and taking its tag away would
    hide the forums under it. Club forums are left to the club checks (their permissions don't
    parse, so they're closed already)."""
    restricted = closable_forums(src, state, phase, forums, tag_map, roots,
                                 lambda f: f.get("can_view_others") is not None
                                 and intval_default(f.get("can_view_others"), 1) == 0,
                                 "ips_author_only_category_ignored", "'see topics posted by others' off")
    if not restricted:
        return
    mods = ips_moderator_rows(src, group_map, member_mod_groups)
    for fid, topics in restricted:
        exempt: set[int] = set()
        for mod in mods:
            if (mod.get("perms") or "").strip() == "*":
                exempt.add(mod["group"])
                continue
            perms = decode_structured(mod.get("perms"))
            if not isinstance(perms, dict) or not perms.get("can_read_all_topics"):
                continue
            scope = perms.get("forums")
            ids = set()
            if isinstance(scope, (dict, list)):
                for v in (scope.values() if isinstance(scope, dict) else scope):
                    try:
                        ids.add(int(v))
                    except (TypeError, ValueError):
                        pass
            if str(scope).strip() == "-1" or fid in ids:
                exempt.add(mod["group"])
        stripped = strip_tag_grants(grants, tag_map[fid], exempt)
        state.diagnostic(phase, "warning", "ips_author_only_forum_restricted",
                          f"IPS forum {fid} ({topics} topics) lets members see only their own topics, which "
                          f"Flarum can't do. Its tag is now limited to Admins"
                          + (f" and the moderators in Flarum group(s) {sorted(exempt)}" if exempt else "")
                          + f"; {len(stripped)} other group(s) lost access, including to the topics they "
                          f"started there. Grant access by hand if the forum's topics may be public.",
                          "forum", fid, tag_map[fid],
                          context={"exempt_groups": sorted(exempt), "stripped_groups": sorted(stripped),
                                   "topics": topics})


# Everything on a restricted tag must be granted *per tag*: flarum/tags'
# DiscussionPolicy denies any discussion.* ability on a discussion with a
# restricted tag unless the actor holds tag<id>.discussion.<ability>, whatever
# the global permission says (and every migrated forum tag is restricted). So
# abilities the IPS forum permissions don't speak to are carried onto each tag a
# group can read from that group's own global grants -- otherwise e.g. every
# member reply needs approval and nobody can flag (both reproduced against a
# real 2.0.1 install). The IPS-mapped ones are excluded: they come from the
# per-forum permissions and moderator abilities above.
_TAG_ABILITIES_FROM_IPS = {
    "discussion.reply", "discussion.reactPosts", "discussion.polls.start", "discussion.polls.vote",
    "discussion.polls.viewResultsWithoutVoting", "discussion.startWithoutApproval", "discussion.replyWithoutApproval",
    *_MODERATOR_ABILITY_MAP.values(),
}
# discussion.* names that are never checked against a discussion (fof/byobu
# registers all of these tagScoped:false and checks them globally), so a
# per-tag copy would be dead weight.
_NOT_TAG_SCOPED = {
    "discussion.startPrivateDiscussionWithUsers", "discussion.addMoreThanTwoUserRecipients",
    "discussion.startPrivateDiscussionWithGroups", "discussion.startPrivateDiscussionWithBlockers",
    "discussion.editUserRecipients", "discussion.editGroupRecipients", "discussion.makePublic",
}


def add_restricted_tag_grants(src: MySQLConn, dst: MySQLConn, groups: dict[int, dict], forums: dict[int, dict],
                              group_map: dict[int, int], tag_map: dict[int, int],
                              grants: dict[int, set[str]],
                              member_mod_groups: Optional[dict[int, int]] = None) -> list[str]:
    """Per-tag approval bypass from IPS's own queue rules, plus each group's
    other global discussion.* abilities mirrored onto the tags it can read.
    Returns the tag-scoped ability names it manages (for replace)."""
    source_of = {target: source for source, target in group_map.items()}
    # One tag per forum, except a merged single-forum category
    # (--merge-single-forum-categories), whose tag goes by its forum's settings.
    forum_of: dict[int, int] = {}
    for forum_id, tag_id in tag_map.items():
        if tag_id not in forum_of or intval_default(forums.get(forum_of[tag_id], {}).get("sub_can_post"), 1) == 0:
            forum_of[tag_id] = forum_id
    mod_rows = ips_moderator_rows(src, group_map, member_mod_groups)
    unrestricted_mods = {m["group"] for m in mod_rows if (m["perms"] or "").strip() == "*"}
    # A per-member moderator's group holds no posting rights of its own (those come from
    # the member's IPS groups), so an unrestricted one gets the queue bypass on every tag
    # directly, as an unrestricted moderator group does where it can post.
    for m in mod_rows:
        if m["type"] == "m" and m["group"] in unrestricted_mods:
            for tag_id in tag_map.values():
                grants.setdefault(m["group"], set()).update(
                    {f"tag{tag_id}.discussion.startWithoutApproval", f"tag{tag_id}.discussion.replyWithoutApproval"})
    own_global: dict[int, set[str]] = {}
    for row in dst.fetchall("SELECT group_id, permission FROM group_permission"):
        if not row["permission"].startswith("tag"):
            own_global.setdefault(int(row["group_id"]), set()).add(row["permission"])
    managed: set[str] = {"discussion.startWithoutApproval", "discussion.replyWithoutApproval"}
    for target_group_id, held in list(grants.items()) + [(g, set()) for g in own_global if g not in grants]:
        group = groups.get(source_of.get(target_group_id, -1), {})
        # \IPS\forums\Topic::moderateNewItems()/moderateNewComments(): queued when the
        # forum's preview_posts asks for it (1 both, 2 topics, 3 posts) and the
        # group lacks g_avoid_q, or always for a g_mod_preview group (the
        # time-limited g_mod_post_unit form is treated as expired).
        always_queued = bool(intval_default(group.get("g_mod_preview"), 0)) \
            and not intval_default(group.get("g_mod_post_unit"), 0)
        avoid_q = bool(intval_default(group.get("g_avoid_q"), 0)) or target_group_id in unrestricted_mods
        mirrored = {p for p in own_global.get(target_group_id, set()) | {p for p in held if not p.startswith("tag")}
                    if p.startswith("discussion.") and p not in _TAG_ABILITIES_FROM_IPS | _NOT_TAG_SCOPED}
        managed |= mirrored
        for tag_id in tag_map.values():
            preview = intval_default(forums.get(forum_of.get(tag_id, -1), {}).get("preview_posts"), 0)
            if f"tag{tag_id}.startDiscussion" in held and not always_queued \
                    and (avoid_q or preview not in (1, 2)):
                grants.setdefault(target_group_id, set()).add(f"tag{tag_id}.discussion.startWithoutApproval")
            if f"tag{tag_id}.discussion.reply" in held and not always_queued \
                    and (avoid_q or preview not in (1, 3)):
                grants.setdefault(target_group_id, set()).add(f"tag{tag_id}.discussion.replyWithoutApproval")
            if f"tag{tag_id}.viewForum" in held:
                for ability in mirrored:
                    grants.setdefault(target_group_id, set()).add(f"tag{tag_id}.{ability}")
    return sorted(managed)


def ips_group_allows_topics(value) -> bool:
    """An IPS per-content-type group option (g_edit_posts, g_hide_own_posts, g_delete_own_posts):
    '1' for every content type, or a comma list of item classes, as the ACP's per-type checkboxes
    store it. A forum post counts when the list holds IPS\\forums\\Topic: the checks look at the
    post's *item*, its topic (Comment::canEdit()/canHide()/canDelete())."""
    allowed = str(value or "").strip()
    return allowed == "1" or "IPS\\forums\\Topic" in [c.strip() for c in allowed.split(",")]


def ips_own_post_edit_window(group: dict) -> str:
    """A group's own-post editing in Flarum's allow_post_editing terms: '-1' (no time limit), a
    number of minutes, or '0' (none). IPS (Comment::canEdit()): g_edit_posts lets members edit
    their own posts, for g_edit_cutoff minutes after posting (0 = no limit), and never in a locked
    topic (Flarum: no reply, no edit). Moderators with edit permission are exempt, which Flarum's
    editPosts grant covers. Item::canEdit() applies the same window to the topic's own form, where
    its title is edited, so this is also the window for allow_renaming."""
    if not ips_group_allows_topics(group.get("g_edit_posts")):
        return "0"
    cutoff = intval_default(group.get("g_edit_cutoff"), 0)
    return "-1" if cutoff <= 0 else str(cutoff)


def ips_own_post_removal(group: dict) -> str:
    """A group's removal of its own replies in Flarum's allow_hide_own_posts terms: '-1' or '0'.
    IPS has two options, neither with a time limit: hide (g_hide_own_posts, Comment::canHide())
    and delete (g_delete_own_posts, Comment::canDelete()), both for replies only (not a topic's
    first post). Flarum members can only hide their own posts, so either one becomes that."""
    return "-1" if ips_group_allows_topics(group.get("g_hide_own_posts")) \
        or ips_group_allows_topics(group.get("g_delete_own_posts")) else "0"


# Flarum settings that IPS sets per group, taken from IPS Members: (setting, what it governs,
# the group's value, the diagnostic code when other groups differ, and when Members has none).
_OWN_CONTENT_WINDOWS = (
    ("allow_post_editing", "own-post editing", ips_own_post_edit_window,
     "ips_post_edit_window_differs", "ips_post_editing_off"),
    ("allow_renaming", "renaming own discussions", ips_own_post_edit_window,
     "ips_renaming_window_differs", "ips_renaming_off"),
    ("allow_hide_own_posts", "deleting own posts", ips_own_post_removal,
     "ips_own_post_removal_differs", None),
)


def set_own_content_windows(src: MySQLConn, dst: MySQLConn, state: StateStore, phase: str, groups: dict[int, dict],
                            group_map: dict[int, int]) -> None:
    """Flarum's own-post editing, own-discussion renaming and own-post hiding windows are each one
    site-wide setting, where IPS has one per group. Take the Members group's, as the group every
    member and every new sign-up is in; groups with members that differ get a warning. Groups
    mapped onto Admin or Mod, and guests, are left out: they edit any post anyway, or none."""
    members = groups.get(3)
    if not members or not dst.table_exists("settings"):
        return
    populated: dict[int, bool] = {}

    def has_members(gid: int) -> bool:
        # Only groups someone is in (primary or secondary) lose anything.
        if gid not in populated:
            populated[gid] = bool(src.count("SELECT COUNT(*) c FROM core_members WHERE member_group_id=%s "
                                            "OR FIND_IN_SET(%s, mgroup_others)", (gid, gid)))
        return populated[gid]

    for setting, what, of_group, differs_code, off_code in _OWN_CONTENT_WINDOWS:
        window = of_group(members)
        dst_set_setting(dst, setting, window)
        differ = [gid for gid, g in sorted(groups.items())
                  if gid not in (2, 3) and group_map.get(gid) not in (None, 1, _FLARUM_MOD_GROUP)
                  and of_group(g) != window and has_members(gid)]
        if differ:
            state.diagnostic(phase, "warning", differs_code,
                              f"Flarum has one setting for {what} for everyone, set from IPS Members "
                              f"({describe_edit_window(window)}); IPS group(s) {differ} had another, "
                              f"which they lose.", context={"groups": differ, "setting": setting, "value": window})
        if window == "0" and off_code:
            state.diagnostic(phase, "warning", off_code,
                              f"IPS Members can't do this ({what}), so {setting} is 0 (never). Flarum's admin "
                              f"panel labels 0 as 'Indefinitely'; it isn't.")
        log(f"[{phase}] {what}: {describe_edit_window(window)} ({setting}={window}, from IPS Members)")


def describe_edit_window(window: str) -> str:
    return {"-1": "no time limit", "0": "not allowed"}.get(window, f"{window} minutes after posting")


def ips_group_allows_signatures(group: dict) -> bool:
    """IPS's per-group signature switch, as Member::canEditSignature() reads g_signature_limits
    ('disabled:max images:width:height:max urls:max lines', the ACP's form): signatures are off
    when the first field is set, or when max lines is 0 (a blank field means unlimited). A group
    with no limits saved at all leaves max lines unset, which PHP 8 compares equal to 0: off."""
    parts = str(group.get("g_signature_limits") or "").split(":")
    if parts[0].strip() not in ("", "0"):
        return False
    return len(parts) > 5 and parts[5].strip() != "0"


def ips_signatures_enabled(src: MySQLConn) -> bool:
    """IPS's site-wide 'Enable signatures' (signatures_enabled): when it's off, nobody's
    signature is shown or editable, whatever their group allows."""
    return ips_setting(src, "signatures_enabled") not in (None, "", "0")


# fof/byobu seeds no permissions, so without these only admins can start a PM.
_BYOBU_PERMISSIONS = ("discussion.startPrivateDiscussionWithUsers", "discussion.addMoreThanTwoUserRecipients",
                      "user.viewPrivateDiscussionsWhenFlagged", "discussion.startPrivateDiscussionWithBlockers")


def add_private_message_grants(src: MySQLConn, dst: MySQLConn, state: StateStore, phase: str,
                               groups: dict[int, dict], group_map: dict[int, int],
                               grants: dict[int, set[str]],
                               member_mod_groups: Optional[dict[int, int]] = None) -> list[str]:
    """IPS messenger access is the core/messaging front module's permission
    (Member::canUseMessenger() -> canAccessModule), members only; the recipient
    cap is g_max_mass_pm (-1 unlimited), and byobu counts the sender, so "more
    than two users" means more than one recipient. Reported PMs are visible to
    IPS's unrestricted moderators. A member who switched their messenger off
    (members_disable_pm 1, migrate_member_preferences()) can still be messaged by
    any moderator (Conversation::memberCanReceiveNewMessage()), which is byobu's
    startPrivateDiscussionWithBlockers. Not mapped (no IPS equivalent, left
    admin-only): messaging groups, making a PM public, and editUserRecipients -- IPS lets any participant *add* people but
    only the starter remove them, and byobu's permission covers both."""
    if not flarum_extension_enabled(dst, "fof-byobu"):
        return []
    module = None
    if src.table_exists("core_modules"):
        module = src.fetchone(
            "SELECT p.perm_view FROM core_modules m JOIN core_permission_index p "
            "ON p.app='core' AND p.perm_type='module' AND p.perm_type_id=m.sys_module_id "
            "WHERE m.sys_module_application='core' AND m.sys_module_key='messaging' AND m.sys_module_area='front'")
    if not module:
        state.diagnostic(phase, "warning", "ips_messenger_permission_missing",
                          "Could not read IPS's messenger module permission; no private-message "
                          "permissions were granted (only admins can start PMs until set in Flarum).")
        return list(_BYOBU_PERMISSIONS)
    for source_group_id, group in groups.items():
        if source_group_id == 2 or group_map.get(source_group_id) in (None, 1):
            continue
        if permission_allows(module.get("perm_view"), source_group_id):
            target = group_map[source_group_id]
            grants.setdefault(target, set()).add("discussion.startPrivateDiscussionWithUsers")
            max_recipients = intval_default(group.get("g_max_mass_pm"), 1)
            if max_recipients == -1 or max_recipients > 1:
                grants[target].add("discussion.addMoreThanTwoUserRecipients")
    for mod in ips_moderator_rows(src, group_map, member_mod_groups):
        grants.setdefault(mod["group"], set()).add("discussion.startPrivateDiscussionWithBlockers")
        if (mod["perms"] or "").strip() == "*":
            grants[mod["group"]].add("user.viewPrivateDiscussionsWhenFlagged")
    return list(_BYOBU_PERMISSIONS)


def finalize_permissions(dst: MySQLConn, state: StateStore) -> None:
    removed = normalize_permissions(dst)
    checkpoint(dst, state)
    log(f"[permissions-normalize] done: {removed} redundant grants removed")


def normalize_permissions(dst: MySQLConn) -> int:
    """Drop grants Flarum can never consult, matching what its own permission
    grid saves (PermissionDropdown: Everyone, Members, *or* specific groups).
    Every user holds Guest's permissions and every confirmed user Member's
    (User::permissions()), and admins bypass checks, so a row is redundant when
    it's on Admin, or on any other group while Guest or Member has the same
    permission. Access is unchanged. Idempotent; runs at the end of every run."""
    holders: dict[str, set[int]] = {}
    for row in dst.fetchall("SELECT group_id, permission FROM group_permission"):
        holders.setdefault(row["permission"], set()).add(int(row["group_id"]))
    redundant: list[tuple[int, str]] = []
    for permission, group_ids in holders.items():
        keep = {2} if 2 in group_ids else ({3} if 3 in group_ids else group_ids - {1})
        redundant += [(g, permission) for g in group_ids if g not in keep]
    for i in range(0, len(redundant), 500):
        chunk = redundant[i:i + 500]
        dst.execute("DELETE FROM group_permission WHERE " + " OR ".join(["(group_id=%s AND permission=%s)"] * len(chunk)),
                    tuple(v for pair in chunk for v in pair))
    return len(redundant)


# core_groups.g_bitoptions bit for "Can view who gave reputation?" (IPS\Member\Group).
IPS_GBW_VIEW_REPS = 524288
# core_groups.g_bitoptions: members of the group can't be ignored (IPS\\Member\\Group).
IPS_GBW_CANNOT_BE_IGNORED = 536870912
# core_groups.g_bitoptions: "Can upload a cover photo?" (IPS\\Member\\Group).
IPS_GBW_ALLOW_UPLOAD_BGIMAGE = 262144
# ernestdefoe/backdrop's "Upload own profile cover" (it gives Members it, and the gallery's
# "choose" permission, on install).
BACKDROP_UPLOAD_PERMISSION = "ernestdefoe-backdrop.set"


def ips_ignore_system_on(src: MySQLConn) -> bool:
    """IPS's 'Allow members to ignore other members' (ignore_system_on); off, nobody can be
    ignored (Member::canBeIgnored())."""
    return ips_setting(src, "ignore_system_on") not in ("", "0")


def ips_moderator_unignorable(perms: Optional[str]) -> bool:
    """Member::canBeIgnored(): a moderator can be ignored only with the moderator permission
    can_moderator_be_ignored; '*' (every permission) includes it."""
    if (perms or "").strip() == "*":
        return False
    decoded = decode_structured(perms)
    return not (isinstance(decoded, dict) and decoded.get("can_moderator_be_ignored"))


def replace_ips_permissions(dst: MySQLConn, group_ids: list[int], tag_ids: list[int],
                             grants: dict[int, set[str]], extra_global: Iterable[str] = (),
                             extra_tag: Iterable[str] = ()) -> None:
    controlled = ["fof-upload.upload", "fof-upload.download", *extra_global]
    for tag_id in tag_ids:
        for permission in ("viewForum", "startDiscussion", "discussion.reply", "discussion.rename",
                            "discussion.sticky", "discussion.lock", "discussion.editPosts", "discussion.hide",
                            "discussion.hidePosts", "discussion.tag", "discussion.reactPosts",
                            "discussion.polls.start", "discussion.polls.vote",
                            "discussion.polls.viewResultsWithoutVoting", "fof-upload.download", *extra_tag):
            controlled.append(f"tag{int(tag_id)}.{permission}")

    group_ids = sorted(set(int(g) for g in group_ids))
    for gi in range(0, len(group_ids), 100):
        g_chunk = group_ids[gi:gi + 100]
        for pi in range(0, len(controlled), 500):
            p_chunk = controlled[pi:pi + 500]
            dst.execute(
                f"DELETE FROM group_permission WHERE group_id IN ({sql_in(len(g_chunk))}) "
                f"AND permission IN ({sql_in(len(p_chunk))})",
                tuple(g_chunk) + tuple(p_chunk),
            )

    has_created_at = dst.column_exists("group_permission", "created_at")
    now = utc_now()
    for group_id, permissions in grants.items():
        for permission in permissions:
            row = {"group_id": int(group_id), "permission": permission}
            if has_created_at:
                row["created_at"] = now
            dst.insert_ignore("group_permission", row)


def migrate_permissions(src: MySQLConn, dst: MySQLConn, state: StateStore, group_map: dict[int, int],
                         tag_map: dict[int, int], forums: dict[int, dict], roots: dict[int, int],
                         guests_see_reactions: bool = False,
                         member_mod_groups: Optional[dict[int, int]] = None,
                         signatures_mode: Optional[str] = None) -> None:
    """Port of InvisionImporter::importPermissions(): viewForum/startDiscussion/
    discussion.reply/fof-upload.download per forum (also granted at the root
    tag, since Flarum's tag permissions are commonly checked against the
    primary/root tag), a global fof-upload.upload for groups with an
    attachment quota, and moderator ability grants.

    Also grants discussion.reactPosts and discussion.polls.{start,vote}
    alongside discussion.reply: IPS has no separate per-forum reaction or
    poll permission at all (reacting/polling is gated by nothing beyond
    ordinary read/reply access), so whichever groups could reply in a forum
    are exactly the groups that should be able to react or start/vote on
    polls in it too -- confirmed against fof/reactions' own source
    (ReactPostPolicy::react() returns null for the ordinary case, deferring
    to Flarum core's generic Post/DiscussionPolicy fallback, which resolves
    a Post's 'react' ability to the 'discussion.reactPosts' permission
    exactly like 'hidePosts'/'editPosts' already do) and fof/polls' own
    source (PostPolicy::startPoll() checks $actor->can('polls.start', ...)
    i.e. the 'discussion.polls.start' permission; PollPolicy::vote() checks
    'discussion.polls.vote' the same way). Neither ships any default grant,
    so without this fof/reactions' and fof/polls' own default seeds
    (Admin-only) are all that's left standing after migration, which is what
    was actually observed against a real install for reactions, and the same
    mechanism applies identically to polls."""
    phase = "permissions"
    if state.phase_is_done(phase):
        return
    groups = {int(g["g_id"]): g for g in src.fetchall("SELECT * FROM core_groups")}
    permissions = {int(p["perm_type_id"]): p for p in src.fetchall(
        "SELECT * FROM core_permission_index WHERE app='forums' AND perm_type='forum'"
    )}
    grants: dict[int, set[str]] = {}
    # A merged category's tag is its forum's (--merge-single-forum-categories), so
    # its grants come from the forum alone: a group that could see the category
    # but not the forum must not see the forum's topics now.
    merged = merged_category_ids(tag_map, roots)
    # IPS's "Allow users to view poll results without voting" (allow_result_view, on by default;
    # Poll::canViewResults()) shows results, and so public voters, to anyone who can read the
    # topic. fof/polls shows them only to voters and holders of this per-tag permission.
    poll_results_public = ips_setting(src, "allow_result_view") not in (None, "", "0")
    # haveSignature only lets a member write a signature (fof/signature shows any stored one
    # whatever the author's permissions). Where IPS has signatures on, it follows IPS's group
    # switches. Where IPS has them switched off site-wide, plain --with-signatures (mode 'enabled')
    # is turning them back on, so Members get it, as a fresh fof/signature install gives them
    # (otherwise the old signatures show but nobody could change or remove theirs);
    # --with-signatures=stored and no flag leave it to the admin.
    signatures = dst.column_exists("users", "signature")
    signatures_on = signatures and ips_signatures_enabled(src)
    signatures_for_members = signatures and not signatures_on and signatures_mode == "enabled"
    # flarum/nicknames gives every member user.editOwnNickname on install; IPS's g_dname_changes
    # (0 = no display-name changes, -1 unlimited, N per g_dname_date days) decides it per group.
    nicknames = flarum_extension_enabled(dst, "flarum-nicknames")
    # ernestdefoe/backdrop's upload permission follows IPS's cover-photo switch: a member may
    # change their own cover with g_edit_profile and gbw_allow_upload_bgimage
    # (Member::coverPhoto()). Its gallery ("choose") has no IPS twin and keeps its default.
    covers = dst.column_exists("users", "backdrop_cover")
    # fof/ignore-users: its "Can not be ignored" (notBeIgnored) is IPS's group switch
    # gbw_cannot_be_ignored plus moderators without can_moderator_be_ignored. With IPS's ignore
    # system off, nobody could be ignored, so Members (everyone) get it.
    ignores = dst.table_exists("ignored_user")
    ignore_on = ignores and ips_ignore_system_on(src)
    if ignores and not ignore_on:
        grants.setdefault(3, set()).add("notBeIgnored")

    def grant(target_group_id: int, permission: str) -> None:
        grants.setdefault(target_group_id, set()).add(permission)

    for group in groups.values():
        source_group_id = int(group["g_id"])
        target_group_id = group_map.get(source_group_id)
        if not target_group_id:
            state.diagnostic(phase, "warning", "ips_group_unmapped",
                              "Skipped permissions for an unmapped IPS group.", "group", source_group_id)
            continue

        readable = {fid for fid in forums if fid in tag_map and can_read_forum(source_group_id, fid, forums, permissions, groups)}
        reachable_roots = {roots[fid] for fid in readable}
        # IPS: Item::canCreatePoll() needs g_post_polls and Topic::canCreatePoll() the forum's
        # allow_poll; Poll::canVote() needs g_vote_polls.
        can_poll = bool(intval_default(group.get("g_post_polls"), 1))
        can_vote = bool(intval_default(group.get("g_vote_polls"), 1))

        for forum_id, forum in forums.items():
            tag_id = tag_map.get(forum_id)
            if not tag_id or forum_id in merged:
                continue
            is_root = roots[forum_id] == forum_id
            if forum_id in readable or (is_root and forum_id in reachable_roots):
                grant(target_group_id, f"tag{tag_id}.viewForum")
            if forum_id not in readable:
                continue
            if poll_results_public:
                grant(target_group_id, f"tag{tag_id}.discussion.polls.viewResultsWithoutVoting")
            row = permissions.get(forum_id, {})
            if intval_default(forum.get("sub_can_post"), 1) == 1 and permission_allows(row.get("perm_3"), source_group_id):
                grant(target_group_id, f"tag{tag_id}.startDiscussion")
            if permission_allows(row.get("perm_4"), source_group_id):
                grant(target_group_id, f"tag{tag_id}.discussion.reply")
                grant(target_group_id, f"tag{tag_id}.discussion.reactPosts")
                if can_poll and intval_default(forum.get("allow_poll"), 1):
                    grant(target_group_id, f"tag{tag_id}.discussion.polls.start")
                if can_vote:
                    grant(target_group_id, f"tag{tag_id}.discussion.polls.vote")
            if permission_allows(row.get("perm_5"), source_group_id):
                grant(target_group_id, f"tag{tag_id}.fof-upload.download")
                grant(target_group_id, "fof-upload.download")

        for forum_id in readable:
            root_id = roots[forum_id]
            if root_id == forum_id or root_id not in tag_map:
                continue
            row = permissions.get(forum_id, {})
            root_tag_id = tag_map[root_id]
            if poll_results_public:
                grant(target_group_id, f"tag{root_tag_id}.discussion.polls.viewResultsWithoutVoting")
            if intval_default(forums[forum_id].get("sub_can_post"), 1) == 1 and permission_allows(row.get("perm_3"), source_group_id):
                grant(target_group_id, f"tag{root_tag_id}.startDiscussion")
            if permission_allows(row.get("perm_4"), source_group_id):
                grant(target_group_id, f"tag{root_tag_id}.discussion.reply")
                grant(target_group_id, f"tag{root_tag_id}.discussion.reactPosts")
                # A discussion carries its forum's tag and the category's, and needs the
                # ability on both: the category's follows the forum the poll is in.
                if can_poll and intval_default(forums[forum_id].get("allow_poll"), 1):
                    grant(target_group_id, f"tag{root_tag_id}.discussion.polls.start")
                if can_vote:
                    grant(target_group_id, f"tag{root_tag_id}.discussion.polls.vote")
            if permission_allows(row.get("perm_5"), source_group_id):
                grant(target_group_id, f"tag{root_tag_id}.fof-upload.download")

        # Never for guests. IPS's g_attach_max (-1 = unlimited) only matters
        # inside its post editor, which guests can't reach without posting
        # rights; fof/upload's endpoint stands alone, so a guest grant is
        # anonymous file hosting (reproduced against a real 2.0.1 install).
        if source_group_id != 2 and intval_default(group.get("g_attach_max"), 0) != 0:
            grant(target_group_id, "fof-upload.upload")
        # IPS g_view_board=0 makes the whole site login-only
        # (Dispatcher\Front: no board access without it); Flarum's equivalent is
        # the global viewForum, which a fresh install gives to Guests.
        if intval_default(group.get("g_view_board"), 0):
            grant(target_group_id, "viewForum")
        # IPS's "Can view who gave reputation?" (gbw_view_reps), checked site-wide
        # before a post's reaction list opens (Content\Reactable::reactionTable());
        # fof/reactions' equivalent is the global discussion.canSeeReactions, which
        # has no default grant, so without this only admins could see who reacted.
        # Guests only with --guests-see-reactions, even where IPS allowed them.
        if intval_default(group.get("g_bitoptions"), 0) & IPS_GBW_VIEW_REPS \
                and (source_group_id != 2 or guests_see_reactions):
            grant(target_group_id, "discussion.canSeeReactions")
        if source_group_id != 2:
            # Member::canEditSignature(); its post-count/days threshold (g_sig_unit) has no
            # Flarum equivalent, so a group allowed signatures can write one straight away.
            if signatures_on and ips_group_allows_signatures(group):
                grant(target_group_id, "haveSignature")
            if nicknames and intval_default(group.get("g_dname_changes"), 0) != 0:
                grant(target_group_id, "user.editOwnNickname")
            if ignore_on and intval_default(group.get("g_bitoptions"), 0) & IPS_GBW_CANNOT_BE_IGNORED:
                grant(target_group_id, "notBeIgnored")
            if covers and intval_default(group.get("g_edit_profile"), 0) \
                    and intval_default(group.get("g_bitoptions"), 0) & IPS_GBW_ALLOW_UPLOAD_BGIMAGE:
                grant(target_group_id, BACKDROP_UPLOAD_PERMISSION)
    if signatures_for_members:
        grant(3, "haveSignature")
    if ignore_on:
        for mod in ips_moderator_rows(src, group_map, member_mod_groups):
            if ips_moderator_unignorable(mod.get("perms")):
                grant(mod["group"], "notBeIgnored")

    add_moderator_grants(src, state, phase, group_map, tag_map, roots, grants, member_mod_groups)
    restrict_author_only_forums(src, state, phase, forums, group_map, tag_map, roots, grants, member_mod_groups)
    restrict_password_forums(src, state, phase, forums, group_map, tag_map, roots, grants)
    # fof/polls offers a poll in a new discussion's composer only on the global permission
    # (the forum's canStartPolls); the tag grants above still decide where one is accepted.
    for held in grants.values():
        if any(p.startswith("tag") and p.endswith(".discussion.polls.start") for p in held):
            held.add("discussion.polls.start")
    pm_keys = add_private_message_grants(src, dst, state, phase, groups, group_map, grants, member_mod_groups)
    tag_keys = add_restricted_tag_grants(src, dst, groups, forums, group_map, tag_map, grants, member_mod_groups)
    replace_ips_permissions(dst, list(set(group_map.values()) | set((member_mod_groups or {}).values()) | {3}),
                            list(tag_map.values()), grants,
                            extra_global=["viewForum", "discussion.canSeeReactions", "discussion.polls.start", *pm_keys,
                                          *(["haveSignature"] if signatures else []),
                                          *(["user.editOwnNickname"] if nicknames else []),
                                          *(["notBeIgnored"] if ignores else []),
                                          *([BACKDROP_UPLOAD_PERMISSION] if covers else [])],
                            extra_tag=tag_keys)
    set_own_content_windows(src, dst, state, phase, groups, group_map)
    checkpoint(dst, state)
    state.mark_phase_done(phase)
    log(f"[{phase}] done: {sum(len(v) for v in grants.values())} grants across {len(grants)} groups")


# ───────────────────────────── phase: minimum-post-count forums ────────────
#
# IPS can hide a forum from members with too few posts (forums_forums.min_posts_view)
# and stop them posting in it (min_posts_post). It checks the member's live
# member_posts on every request (Forum::can(), Topic::canView(),
# Topic::getItemsWithPermissionWhere()), with no exemption for staff. Flarum has
# no post-count permission, so --min-posts-groups turns each threshold into a
# hidden "N+ posts" group, seeded from IPS member_posts once, at migration time.
# After that, membership is managed by hand (the user chose this, 2026-11-05).
# Each restricted forum's tag ability moves from Members to the group with the
# smallest threshold at or above the forum's minimum. Rounding up means a
# forum is never easier to reach than it was on IPS.

_MIN_POSTS_ABILITIES = {"view": ("viewForum",), "post": ("startDiscussion", "discussion.reply")}


def min_posts_group_name(threshold: int) -> str:
    return f"{threshold}+ posts"


def parse_min_posts_forum_overrides(values: Optional[list[str]]) -> list[tuple[str, int, Optional[int]]]:
    """--min-posts-forum FORUM=VIEW[/POST] -> [(forum key, view, post or None)]."""
    out = []
    for value in values or []:
        m = re.fullmatch(r"\s*([^=\s]+)\s*=\s*(\d+)\s*(?:/\s*(\d+)\s*)?", value)
        if not m:
            raise ValueError(f"--min-posts-forum takes FORUM=VIEW or FORUM=VIEW/POST (e.g. "
                             f"general-chat=15 or 12=10/10), got '{value}'.")
        out.append((m.group(1), int(m.group(2)), None if m.group(3) is None else int(m.group(3))))
    return out


def plan_min_post_groups(src: MySQLConn, groups_arg: str, overrides: list[tuple[str, int, Optional[int]]]) -> dict:
    """Work out, before anything is written, which forum gets which group.
    Raises ValueError for anything the operator has to fix. Returns
    {"thresholds": [...], "rules": [{forum_id, name, kind, minimum, threshold}], "skipped": [...]}."""
    forums = {int(f["id"]): f for f in src.fetchall(
        "SELECT id, parent_id, name_seo, sub_can_post, redirect_on, redirect_url, "
        "min_posts_view, min_posts_post FROM forums_forums ORDER BY id")}
    minimums = {fid: {"view": max(0, intval_default(f.get("min_posts_view"), 0)),
                      "post": max(0, intval_default(f.get("min_posts_post"), 0))} for fid, f in forums.items()}
    for key, view, post in overrides:
        if key.isdigit():
            matches = [int(key)] if int(key) in forums else []
        else:
            matches = [fid for fid, f in forums.items() if (f.get("name_seo") or "") == key]
        if len(matches) != 1:
            raise ValueError(f"--min-posts-forum: '{key}' matches {len(matches)} IPS forums; give the forum's "
                             f"id or its unique URL name (forums_forums.name_seo)." +
                             (" Ids: " + ", ".join(str(m) for m in matches) if matches else ""))
        minimums[matches[0]]["view"] = view
        if post is not None:
            minimums[matches[0]]["post"] = post

    plan: dict = {"thresholds": [], "rules": [], "skipped": []}
    mode = (groups_arg or "auto").strip().lower()
    wanted = []
    for fid, f in forums.items():
        for kind in ("view", "post"):
            minimum = minimums[fid][kind]
            if not minimum:
                continue
            name = (f.get("name_seo") or "").strip() or f"forum {fid}"
            if is_redirect_forum(f):
                continue
            if intval_default(f.get("sub_can_post"), 1) != 1:
                # A category holds no topics of its own, and in Flarum every
                # sub-forum's discussions also carry the category's tag, so
                # restricting it would hide all its sub-forums too. IPS doesn't
                # do that (Topic::canView() checks only the topic's own forum).
                plan["skipped"].append({"forum_id": fid, "name": name, "kind": kind, "minimum": minimum})
                continue
            wanted.append({"forum_id": fid, "name": name, "kind": kind, "minimum": minimum})
    if mode == "off":
        plan["skipped"] = []
        plan["off"] = wanted
        return plan
    if mode == "auto":
        thresholds = sorted({w["minimum"] for w in wanted})
    else:
        tokens = [t.strip() for t in mode.split(",") if t.strip()]
        if not tokens or not all(re.fullmatch(r"\d+\+?", t) for t in tokens):
            raise ValueError(f"--min-posts-groups takes auto, off, or comma-separated post counts "
                             f"(e.g. 5,15,25, or 5,15,25+), got '{groups_arg}'.")
        thresholds = sorted({int(t.rstrip("+")) for t in tokens})
        if thresholds[0] < 1:
            raise ValueError(f"--min-posts-groups post counts must be 1 or more, got '{groups_arg}'.")
        plus = [int(t.rstrip("+")) for t in tokens if t.endswith("+")]
        if plus and (len(plus) > 1 or plus[0] != thresholds[-1]):
            raise ValueError(f"--min-posts-groups {groups_arg}: '+' goes only on the highest post count "
                             f"({thresholds[-1]}+), meaning forums that need more are lowered to it.")
        # "N+" on the highest: forums needing more are lowered to N without asking.
        plan["cap_agreed"] = bool(plus)
    for w in wanted:
        fitting = [t for t in thresholds if t >= w["minimum"]]
        # Above the highest threshold: the only fit is lowering the forum's
        # minimum to that threshold, which loosens it, so main() asks first
        # (confirm_min_post_caps()). "capped" marks those rules.
        plan["rules"].append({**w, "threshold": fitting[0] if fitting else thresholds[-1],
                              "capped": not fitting})
    plan["thresholds"] = thresholds
    return plan


def confirm_min_post_caps(plan: dict, groups_arg: str, test: bool, assume_yes: bool) -> bool:
    """Ask before lowering any forum's minimum to the highest threshold.
    True to go ahead. --test only reports; --yes, or no terminal to ask on,
    is not taken as agreement, since it would loosen access."""
    capped = [r for r in plan["rules"] if r.get("capped")]
    if not capped:
        return True
    highest = plan["thresholds"][-1]
    if plan.get("cap_agreed"):
        for r in capped:
            log(f"  forum {r['forum_id']} {r['name']}: needs {r['minimum']} posts to {r['kind']}; lowered to "
                f"{highest} ('{highest}+' in --min-posts-groups)")
        return True
    warn(f"--min-posts-groups {groups_arg}: {len(capped)} forum rule(s) need more posts than the highest "
         f"threshold ({highest}):")
    for r in capped:
        warn(f"  forum {r['forum_id']} {r['name']}: {r['minimum']} posts to {r['kind']}")
    if test:
        log(f"A real run will ask whether to lower these to {highest} (the '{min_posts_group_name(highest)}' group).")
        return True
    if assume_yes or not sys.stdin.isatty():
        why = "--yes doesn't cover this; re-run without it to be asked" if assume_yes else \
            "there's no terminal to ask on; run it interactively to be asked"
        warn(f"Not lowering them without asking ({why}). Or write the highest as '{highest}+' in "
             f"--min-posts-groups to lower them, add a threshold of at least "
             f"{max(r['minimum'] for r in capped)}, or lower these forums' minimums with --min-posts-forum.")
        return False
    answer = input(f"Lower these forums' minimums to {highest} posts, making '{min_posts_group_name(highest)}' "
                   f"their group? [y/N] ")
    return answer.strip().lower() in ("y", "yes")


def describe_min_post_plan(plan: dict) -> list[str]:
    if plan.get("off"):
        return [f"--min-posts-groups off: {len(plan['off'])} IPS minimum-post rule(s) will NOT be enforced "
                f"(every member who could otherwise see those forums will)."]
    lines = []
    for r in plan["rules"]:
        rounded = f" (rounded up from {r['minimum']})" if r["threshold"] > r["minimum"] else ""
        if r.get("capped"):
            rounded = f" (LOWERED from {r['minimum']}: above the highest threshold)" if plan.get("cap_agreed") \
                else f" if you agree below (needs {r['minimum']}: above the highest threshold)"
        lines.append(f"forum {r['forum_id']} {r['name']}: {r['kind']} -> '{min_posts_group_name(r['threshold'])}'{rounded}")
    for s in plan["skipped"]:
        lines.append(f"forum {s['forum_id']} {s['name']}: {s['kind']} minimum {s['minimum']} skipped (a category)")
    return lines


def _hide_min_post_only_parents(dst: MySQLConn, state: StateStore, phase: str, plan: dict,
                                tag_map: dict[int, int]) -> int:
    """IPS's forum index shows a category only if the member can view at least
    one forum in it (`{{if $category->can('view') && $category->hasChildren()}}`
    in the forums `index` template; hasChildren()'s view check applies
    min_posts_view, Forum::loadIntoMemory()). Flarum shows a parent tag to
    anyone holding its own viewForum, so once every sub-forum of a category is
    limited to "N+ posts" groups, a 0-post member saw the category empty
    (user report 2026-11-06: Community, Trade). Give the parent's viewForum to
    the groups that can view one of its children instead (and only them).

    Only restricted parents whose Guest/Member view comes from the IPS
    category's own permissions are changed; a parent with any child Guest or
    Member can still view is left alone. Returns how many parents changed."""
    touched = sorted({tag_map[r["forum_id"]] for r in plan["rules"]
                      if r["kind"] == "view" and tag_map.get(r["forum_id"])})
    if not touched:
        return 0
    parent_ids = sorted({int(row["parent_id"]) for row in dst.fetchall(
        f"SELECT DISTINCT parent_id FROM tags WHERE parent_id IS NOT NULL AND id IN ({sql_in(len(touched))})",
        tuple(touched))})
    has_perm_created_at = dst.column_exists("group_permission", "created_at")

    def view_holders(tag_id: int) -> set[int]:
        return {int(row["group_id"]) for row in dst.fetchall(
            "SELECT group_id FROM group_permission WHERE permission=%s", (f"tag{tag_id}.viewForum",))}

    changed = 0
    for parent_id in parent_ids:
        parent = dst.fetchone("SELECT name, is_restricted FROM tags WHERE id=%s", (parent_id,))
        if not parent or not int(parent["is_restricted"] or 0):
            continue
        children = dst.fetchall("SELECT id, is_restricted FROM tags WHERE parent_id=%s", (parent_id,))
        child_viewers: set[int] = set()
        open_child = False
        for child in children:
            holders = view_holders(int(child["id"]))
            if not int(child["is_restricted"] or 0) or holders & {2, 3}:
                open_child = True
                break
            child_viewers |= holders
        if open_child or not children:
            continue
        permission = f"tag{parent_id}.viewForum"
        holders = view_holders(parent_id)
        if not holders & {2, 3}:
            continue
        # Shown on IPS only to those who can view the category *and* a forum in
        # it. Every user holds Member's grants, so with Member on the parent that
        # is exactly the child viewers. A group the parent names (e.g. Mod) but no
        # child does would just see it empty again.
        new_holders = child_viewers - {1}
        dst.execute("DELETE FROM group_permission WHERE permission=%s", (permission,))
        for group_id in sorted(new_holders):
            row = {"group_id": group_id, "permission": permission}
            if has_perm_created_at:
                row["created_at"] = utc_now()
            dst.insert_ignore("group_permission", row)
        names = [str(row["name_singular"]) for row in dst.fetchall(
            f"SELECT name_singular FROM `groups` WHERE id IN ({sql_in(len(new_holders))}) ORDER BY id",
            tuple(sorted(new_holders)))] if new_holders else []
        state.diagnostic(phase, "info", "ips_min_posts_category_hidden",
                         f"Category {parent['name']}: every forum in it needs a minimum post count, so, as on "
                         f"IPS, it is now shown only to {', '.join(names) or 'admins'}.", "tag", parent_id, parent_id)
        changed += 1
    return changed


def migrate_min_post_groups(src: MySQLConn, dst: MySQLConn, state: StateStore, plan: dict,
                            tag_map: dict[int, int], user_map: dict[int, int]) -> None:
    phase = "min_post_groups"
    if state.phase_is_done(phase):
        return
    for w in plan.get("off", []):
        state.diagnostic(phase, "warning", "ips_min_posts_not_enforced",
                         f"IPS forum {w['name']} needs {w['minimum']} posts to {w['kind']}, but "
                         f"--min-posts-groups off: no minimum applies in Flarum.", "forum", w["forum_id"])
    for s in plan["skipped"]:
        state.diagnostic(phase, "warning", "ips_min_posts_category_skipped",
                         f"IPS category {s['name']} has a {s['minimum']}-post minimum to {s['kind']}; not "
                         f"applied, since restricting a Flarum parent tag would hide all its sub-forums.",
                         "forum", s["forum_id"])
    if not plan["thresholds"]:
        state.mark_phase_done(phase)
        return

    has_created_at = dst.column_exists("groups", "created_at")
    group_ids: dict[int, int] = {}
    for threshold in plan["thresholds"]:
        name = min_posts_group_name(threshold)
        existing = dst.fetchone("SELECT id FROM `groups` WHERE name_singular=%s", (name,))
        if existing:
            group_ids[threshold] = int(existing["id"])
        else:
            row = {"name_singular": name, "name_plural": name, "color": None, "icon": None, "is_hidden": 1}
            if has_created_at:
                row["created_at"] = utc_now()
            group_ids[threshold] = dst.insert("groups", row)
        state.put_map("min_posts_group", threshold, group_ids[threshold])
    checkpoint(dst, state)

    # Seed membership from IPS's own count. Cumulative: 30 posts puts a
    # member in 5+, 15+ and 25+, so each forum needs only its own group.
    seeded = 0
    for member in src.fetchall("SELECT member_id, member_posts FROM core_members WHERE member_id > 0"):
        user_id = user_map.get(int(member["member_id"]))
        if not user_id:
            continue
        posts = intval_default(member.get("member_posts"), 0)
        for threshold, group_id in group_ids.items():
            if posts >= threshold:
                dst_attach_group(dst, user_id, group_id)
                seeded += 1
                if seeded % 500 == 0:
                    checkpoint(dst, state)
    checkpoint(dst, state)

    has_perm_created_at = dst.column_exists("group_permission", "created_at")
    for r in plan["rules"]:
        tag_id = tag_map.get(r["forum_id"])
        if not tag_id:
            continue
        group_id = group_ids[r["threshold"]]
        dst.execute("UPDATE tags SET is_restricted=1 WHERE id=%s", (tag_id,))
        mapped = False
        for ability in _MIN_POSTS_ABILITIES[r["kind"]]:
            permission = f"tag{tag_id}.{ability}"
            holders = {int(row["group_id"]) for row in dst.fetchall(
                "SELECT group_id FROM group_permission WHERE permission=%s", (permission,))}
            dst.execute("DELETE FROM group_permission WHERE permission=%s", (permission,))
            if holders & {2, 3}:
                row = {"group_id": group_id, "permission": permission}
                if has_perm_created_at:
                    row["created_at"] = utc_now()
                dst.insert_ignore("group_permission", row)
                mapped = True
            elif holders - {1}:
                # Flarum can't say "in group X *and* has N posts". Fail closed:
                # nobody but admins, until an admin grants it by hand.
                state.diagnostic(phase, "warning", "ips_min_posts_group_restricted",
                                 f"IPS forum {r['name']} needs {r['minimum']} posts to {r['kind']} and is also "
                                 f"limited to particular groups, which Flarum can't combine: {permission} is now "
                                 f"admin-only. Grant it by hand.", "forum", r["forum_id"], tag_id)
        if not mapped:
            continue
        if r.get("capped"):
            state.diagnostic(phase, "warning", "ips_min_posts_lowered",
                             f"IPS forum {r['name']} needed {r['minimum']} posts to {r['kind']}; lowered, as "
                             f"agreed (prompt or 'N+'), to the highest threshold: group "
                             f"'{min_posts_group_name(r['threshold'])}'.", "forum", r["forum_id"], tag_id)
            continue
        rounded = f", rounded up from {r['minimum']}" if r["threshold"] != r["minimum"] else ""
        state.diagnostic(phase, "info", "ips_min_posts_mapped",
                         f"IPS forum {r['name']}: {r['kind']} now needs group "
                         f"'{min_posts_group_name(r['threshold'])}'{rounded}.", "forum", r["forum_id"], tag_id)
    hidden_parents = _hide_min_post_only_parents(dst, state, phase, plan, tag_map)
    checkpoint(dst, state)
    state.mark_phase_done(phase)
    if hidden_parents:
        log(f"[{phase}] {hidden_parents} categor{'y' if hidden_parents == 1 else 'ies'} now hidden from members "
            f"who can't see any of their forums")
    log(f"[{phase}] done: {len(group_ids)} groups, {seeded} memberships, {len(plan['rules'])} forum rules")


# ───────────────────────────── selection SQL (mirrors PHP query builders) ──
#
# These mirror InvisionImporter::selectedTopics()/selectedPosts()/
# selectedAttachments(): a topic counts if it's visible, its recorded first
# post is visible, it isn't a moved/link shell, and its forum isn't a
# redirect-only forum.
#
# **Visibility vocabulary** — taken verbatim from IPS 4.x's own
# `\IPS\Content::hidden()` docblock (read directly out of the real site's
# `system/Content/Content.php`), not guessed:
#
#   `forums_topics.approved` (the "approved" alias):
#        1 = visible   0 = awaiting approval   -1 = hidden by a moderator
#       -2 = pending deletion   -3 = guest post before registering
#   `forums_posts.queued` (the "hidden" alias — `'hidden' => 'queued'` in
#   the real `applications/forums/sources/Topic/Post.php`):
#        0 = visible   1 = awaiting approval   -1 = hidden by a moderator
#        2 = its topic is hidden   -2 = pending deletion   -3 = guest post
#
# **`pdelete_time` is deliberately NOT consulted.** The PHP reference tool
# filters on `pdelete_time = 0` (`InvisionImporter.php` lines 277/850/863/
# 880) and this script inherited that verbatim — but it is a dead IP.Board
# 3.x column that IPS 4.x never reads or writes: the only two references to
# it anywhere in the real 4.7 codebase are `forums/data/schema.json` and
# `core/setup/upg_32000/upgrade.php` (the 3.2.0 upgrader). Treating it as a
# soft-delete marker silently excluded content that is plainly visible on
# the live site — on the validated dataset, a 31-post topic (stale
# `pdelete_time` from 2014, `queued = 0`) plus 7 individually visible
# posts. Soft-deletion in 4.x is `queued`/`approved`, nothing else.

_HIDDEN_TOPIC_STATES = (1, -1)      # visible + hidden-by-moderator
_VISIBLE_TOPIC_STATES = (1,)
_HIDDEN_POST_STATES = (0, -1, 2)    # visible + hidden-by-moderator + topic-hidden
_VISIBLE_POST_STATES = (0,)
# Awaiting-approval (1/0) and pending-deletion (-2) content is excluded
# either way: the first was never published, and the second is already
# queued for permanent destruction (IPS records it in `core_deletion_log`).


def _sql_int_list(values: tuple[int, ...]) -> str:
    return ",".join(str(int(v)) for v in values)


def topic_states_sql(include_hidden: bool) -> str:
    return _sql_int_list(_HIDDEN_TOPIC_STATES if include_hidden else _VISIBLE_TOPIC_STATES)


def post_states_sql(include_hidden: bool) -> str:
    return _sql_int_list(_HIDDEN_POST_STATES if include_hidden else _VISIBLE_POST_STATES)


# Archived topics. IPS's archive task (forums/tasks/archive.php) moves a topic's posts from
# forums_posts into forums_archive_posts, same id (archive_id = pid) and the same columns under
# other names, then marks the topic topic_archive_status 1. While it works (2), and while the
# unarchive task restores a topic (4), some posts are in both tables. Everything else that refers
# to a post (attachments, reactions, quotes, anonymity) keeps the pid, so reading archived posts
# as if they were in forums_posts is all it takes: _POSTS_SOURCE is that table, or, when the local
# archive has rows, forums_posts plus the archived posts it doesn't already hold. An archive on a
# separate database server (archive_remote_sql_host) can't be read; preflight warns.
_ARCHIVE_COLUMNS = {   # forums_posts column -> forums_archive_posts column (the task's own mapping)
    "pid": "archive_id", "topic_id": "archive_topic_id", "author_id": "archive_author_id",
    "author_name": "archive_author_name", "post_date": "archive_content_date",
    "post": "archive_content", "queued": "archive_queued", "edit_time": "archive_edit_time",
    "append_edit": "archive_show_edited_by", "edit_name": "archive_edit_name",
    "ip_address": "archive_ip_address",
}
_POSTS_SOURCE = "forums_posts"
_IPS_ARCHIVED_STATES = (1, 2, 4)   # Topic::isArchived(): ARCHIVE_DONE, ARCHIVE_WORKING, ARCHIVE_RESTORE


def configure_posts_source(src: MySQLConn) -> int:
    """Point _POSTS_SOURCE at forums_posts plus the local archive, if it has posts. Returns how
    many archived posts that adds."""
    global _POSTS_SOURCE
    _POSTS_SOURCE = "forums_posts"
    if not src.table_exists("forums_archive_posts"):
        return 0
    archived = src.count("SELECT COUNT(*) c FROM forums_archive_posts a WHERE NOT EXISTS "
                         "(SELECT 1 FROM forums_posts x WHERE x.pid = a.archive_id)")
    if archived:
        columns = [c for c in _ARCHIVE_COLUMNS
                   if src.column_exists("forums_posts", c) and src.column_exists("forums_archive_posts", _ARCHIVE_COLUMNS[c])]
        _POSTS_SOURCE = (f"(SELECT {', '.join(columns)} FROM forums_posts UNION ALL "
                         f"SELECT {', '.join(f'a.{_ARCHIVE_COLUMNS[c]} AS {c}' for c in columns)} "
                         f"FROM forums_archive_posts a WHERE NOT EXISTS "
                         f"(SELECT 1 FROM forums_posts x WHERE x.pid = a.archive_id))")
    return archived


def posts_from_where(include_hidden: bool) -> str:
    return f"""
FROM {_POSTS_SOURCE} p
JOIN forums_topics t ON t.tid = p.topic_id
JOIN {_POSTS_SOURCE} fp ON fp.pid = t.topic_firstpost AND fp.topic_id = t.tid
JOIN forums_forums f ON f.id = t.forum_id
WHERE t.approved IN ({topic_states_sql(include_hidden)})
  AND fp.queued IN ({post_states_sql(include_hidden)})
  AND p.queued IN ({post_states_sql(include_hidden)})
  AND COALESCE(t.state,'') <> 'link' AND COALESCE(t.moved_to,'') = ''
  AND NOT (f.redirect_on = 1 AND COALESCE(f.redirect_url,'') <> '')
"""


def posts_count_query(include_hidden: bool) -> str:
    return f"SELECT COUNT(*) c {posts_from_where(include_hidden)}"


def posts_query(include_hidden: bool, extra_columns: tuple[str, ...] = ()) -> str:
    extra = "".join(f", p.{c}" for c in extra_columns)
    return f"""
SELECT p.pid, p.topic_id, p.author_id, p.author_name, p.post_date, p.post, p.queued,
       t.starter_name, t.topic_firstpost, t.approved AS topic_approved{extra}
{posts_from_where(include_hidden)}
ORDER BY p.topic_id, (CASE WHEN p.pid = t.topic_firstpost THEN 0 ELSE 1 END), COALESCE(p.post_date,0), p.pid
"""


def post_ids_query(include_hidden: bool) -> str:
    return f"SELECT p.pid {posts_from_where(include_hidden)}"


def attachments_query(include_hidden: bool) -> str:
    return f"""
SELECT DISTINCT a.attach_id, a.attach_file, a.attach_location, a.attach_thumb_location, a.attach_is_image,
       a.attach_date, a.attach_member_id, a.attach_filesize, a.attach_img_width, a.attach_img_height,
       a.attach_security_key, am.id2 AS mapped_post_id
FROM core_attachments a
JOIN core_attachments_map am ON am.attachment_id = a.attach_id
JOIN {_POSTS_SOURCE} p ON p.pid = am.id2
JOIN forums_topics t ON t.tid = p.topic_id
JOIN {_POSTS_SOURCE} fp ON fp.pid = t.topic_firstpost AND fp.topic_id = t.tid
JOIN forums_forums f ON f.id = t.forum_id
WHERE am.location_key = 'forums_Forums'
  AND t.approved IN ({topic_states_sql(include_hidden)})
  AND fp.queued IN ({post_states_sql(include_hidden)})
  AND p.queued IN ({post_states_sql(include_hidden)})
  AND COALESCE(t.state,'') <> 'link' AND COALESCE(t.moved_to,'') = ''
  AND NOT (f.redirect_on = 1 AND COALESCE(f.redirect_url,'') <> '')
ORDER BY a.attach_id
"""

# ───────────────────────────── private messages ────────────────────────────
# mt_is_draft/mt_is_deleted/mt_is_system are boolean flags directly on the
# conversation ("message topic"); mt_start_time is the conversation's
# creation time (mt_date is the same value under IPS's own indexing
# convention -- checked directly against real data, not used here).
PM_TOPICS_QUERY = """
SELECT mt_id, mt_title, mt_starter_id, mt_start_time
FROM core_message_topics
WHERE mt_is_draft = 0 AND mt_is_deleted = 0 AND mt_is_system = 0
ORDER BY mt_id
"""

PM_MESSAGES_QUERY = """
SELECT msg_id, msg_topic_id, msg_author_id, msg_date, msg_post
FROM core_message_posts
ORDER BY msg_topic_id, msg_id
"""

# map_user_active, not map_left_time, is IPS's access test (Conversation::canView()). Leaving and
# being removed (deauthorize()) set it to 0 without touching map_left_time; only emptying a
# messenger folder sets both, and re-adding someone (authorize()) clears map_left_time again.
PM_PARTICIPANTS_QUERY = """
SELECT map_topic_id, map_user_id, map_user_active, map_left_time, map_read_time, map_has_unread
FROM core_message_topic_user_map
ORDER BY map_topic_id
"""

# Same shape as ATTACHMENTS_QUERY, scoped to PM attachments instead of forum
# ones (location_key='core_Messaging' rather than 'forums_Forums'; am.id2 is
# the specific message id here, verified directly against real data the same
# way the forum-post mapping was).
PM_ATTACHMENTS_QUERY = """
SELECT DISTINCT a.attach_id, a.attach_file, a.attach_location, a.attach_thumb_location, a.attach_is_image,
       a.attach_date, a.attach_member_id, a.attach_filesize, a.attach_img_width, a.attach_img_height,
       a.attach_security_key, am.id2 AS mapped_post_id
FROM core_attachments a
JOIN core_attachments_map am ON am.attachment_id = a.attach_id
JOIN core_message_posts mp ON mp.msg_id = am.id2
JOIN core_message_topics mt ON mt.mt_id = mp.msg_topic_id
WHERE am.location_key = 'core_Messaging'
  AND mt.mt_is_draft = 0 AND mt.mt_is_deleted = 0 AND mt.mt_is_system = 0
ORDER BY a.attach_id
"""

def topics_query(include_hidden: bool) -> str:
    return f"""
SELECT t.*, fp.topic_id AS fp_topic_id, fp.queued AS fp_queued
FROM forums_topics t
LEFT JOIN {_POSTS_SOURCE} fp ON fp.pid = t.topic_firstpost
WHERE t.approved IN ({topic_states_sql(include_hidden)})
ORDER BY t.tid
"""


# ───────────────────────────── phase: topics ───────────────────────────────

def migrate_topics(src: MySQLConn, dst: MySQLConn, state: StateStore, user_map: dict[int, int],
                    tag_map: dict[int, int], roots: dict[int, int],
                    include_hidden: bool = False) -> dict[int, int]:
    phase = "topics"
    states = topic_states_sql(include_hidden)
    if state.phase_is_done(phase):
        ids = [int(r["tid"]) for r in src.fetchall(f"SELECT tid FROM forums_topics WHERE approved IN ({states})")]
        return map_many_int(state, "topic", ids)

    allowed_post_states = _HIDDEN_POST_STATES if include_hidden else _VISIBLE_POST_STATES
    has_hidden_at = dst.column_exists("discussions", "hidden_at")
    total = src.count(f"SELECT COUNT(*) c FROM forums_topics WHERE approved IN ({states})")
    log(f"[{phase}] {total} approved source topics")
    topic_map: dict[int, int] = {}
    tag_relations: list[tuple[int, int]] = []
    imported = skipped = 0
    conn = src.new_streaming_cursor()
    try:
        with conn.cursor() as cur:
            cur.execute(topics_query(include_hidden))
            for t in cur:
                source_id = int(t["tid"])
                cached = state.get_map("topic", source_id)
                if cached is not None:
                    topic_map[source_id] = cached
                    imported += 1
                    continue
                if (t.get("state") or "open") == "link" or (t.get("moved_to") or "").strip() != "":
                    state.diagnostic(phase, "info", "ips_topic_moved_excluded",
                                      "Excluded moved or link IPS topic.", "topic", source_id)
                    skipped += 1
                    continue
                if t.get("fp_topic_id") is None or int(t["fp_topic_id"]) != source_id \
                        or intval_default(t.get("fp_queued"), 0) not in allowed_post_states:
                    state.diagnostic(phase, "warning", "ips_topic_invalid_first_post",
                                      f"Excluded IPS topic {source_id} ({limit(str(t.get('title') or 'Untitled'), 60)}) — "
                                      f"its recorded first post is missing or not visible"
                                      + ("." if include_hidden else
                                         "; re-run with --with-hidden-content to import it as a hidden post."),
                                      "topic", source_id,
                                      context={"title": t.get("title"), "posts": t.get("posts"),
                                               "first_post_state": intval_default(t.get("fp_queued"), 0)})
                    skipped += 1
                    continue
                forum_id = int(t["forum_id"])
                forum_tag = tag_map.get(forum_id)
                root_source_id = roots.get(forum_id)
                root_tag = tag_map.get(root_source_id) if root_source_id is not None else None
                if not forum_tag or not root_tag:
                    state.diagnostic(phase, "warning", "ips_topic_forum_unmapped",
                                      "Excluded IPS topic in an unmapped forum.", "topic", source_id)
                    skipped += 1
                    continue
                starter_id = intval_default(t.get("starter_id"), 0)
                author_target = None if starter_id == 0 else user_map.get(starter_id)
                created_at = to_datetime(t.get("start_date"))
                # IPS records no "hidden at" timestamp for moderator-hidden
                # content (nothing but the state flag itself is stored — only
                # *deletions* get a `core_deletion_log` row), so the topic's
                # own creation time stands in: Flarum only needs `hidden_at`
                # to be non-NULL to treat the discussion as hidden, and this
                # keeps the value deterministic across re-runs and never in
                # the future. `hidden_user_id` stays NULL (nullable since
                # Flarum's original schema) rather than inventing an actor.
                hidden_at = created_at if (has_hidden_at and intval_default(t.get("approved"), 1) == -1) else None
                # Locked when IPS closed it, or archived it: Topic::canComment() refuses replies to an
                # archived topic (isArchived(): archived, being archived, or being restored).
                locked = (t.get("state") or "open") == "closed" \
                    or intval_default(t.get("topic_archive_status"), 0) in _IPS_ARCHIVED_STATES
                did = dst_discussion(
                    dst, t.get("title") or "Untitled", author_target, created_at,
                    sticky=bool(intval_default(t.get("pinned"), 0)), locked=locked,
                    hidden_at=hidden_at,
                )
                if hidden_at is not None:
                    state.diagnostic(phase, "info", "ips_topic_imported_hidden",
                                      f"Imported IPS topic {source_id} ({limit(str(t.get('title') or 'Untitled'), 60)}) "
                                      f"as a hidden Flarum discussion (it is hidden by a moderator in IPS).",
                                      "topic", source_id, did, context={"title": t.get("title")})
                if starter_id != 0 and author_target is None:
                    state.diagnostic(phase, "warning", "ips_topic_author_unmapped",
                                      "Imported IPS topic without its unmapped source author.",
                                      "topic", source_id, did)
                state.put_map("topic", source_id, did)
                topic_map[source_id] = did
                tag_relations.append((did, root_tag))
                if forum_tag != root_tag:
                    tag_relations.append((did, forum_tag))
                imported += 1
                if imported % 1000 == 0:
                    dst_attach_new_tags(dst, tag_relations)
                    tag_relations.clear()
                    checkpoint(dst, state)
                    log(f"[{phase}] {imported}/{total} topics...")
    finally:
        conn.close()
    dst_attach_new_tags(dst, tag_relations)
    checkpoint(dst, state)
    state.mark_phase_done(phase)
    log(f"[{phase}] done: {imported} imported, {skipped} skipped")
    return topic_map


# ───────────────────────────── phase: forum rules ──────────────────────────

def migrate_forum_rules(src: MySQLConn, dst: MySQLConn, state: StateStore, tag_map: dict[int, int],
                        roots: dict[int, int], content_mode: str) -> None:
    """A forum's rules (forums_forums.show_rules 1 = a link to them, 2 = shown above its topics;
    text in core_sys_lang_words forums_forum_<id>_rules, title _rulestitle or IPS's "Rules") ->
    a pinned, locked discussion in that forum's tag, the closest Flarum has: a tag description
    is plain text, and nothing shows a block above a tag's discussions. Converted like a post
    (its links resolved by the internal-links phase), posted by the first Flarum admin, dated
    at the forum's first topic so it doesn't arrive as the newest discussion. Each discussion is
    finalized here; finalize_counts() recounts the tags and the author.

    IPS never listed its rules as unread content, but a new Flarum discussion is unread for
    everyone (read state only covers migrated topics), so every account present is marked as
    having read it. Members who join later see it unread, which suits a rules post."""
    phase = "forum-rules"
    if state.phase_is_done(phase) or not src.column_exists("forums_forums", "show_rules"):
        return
    forums = src.fetchall("SELECT id FROM forums_forums WHERE show_rules > 0 ORDER BY id")
    admin = dst.fetchone("SELECT u.id FROM users u JOIN group_user g ON g.user_id = u.id "
                         "WHERE g.group_id = 1 ORDER BY u.id LIMIT 1") if forums else None
    created: list[int] = []
    readers = [int(r["id"]) for r in dst.fetchall("SELECT id FROM users")] if forums else []
    mark_read = dst.table_exists("discussion_user")
    for f in forums:
        forum_id = int(f["id"])
        cached = state.get_map("forum-rules", forum_id)
        if cached is not None:
            created.append(cached)
            continue
        words = {r["word_key"]: (r["word_custom"] if r.get("word_custom") not in (None, "") else r.get("word_default"))
                 for r in src.fetchall("SELECT word_key, word_default, word_custom FROM core_sys_lang_words "
                                       "WHERE lang_id = (SELECT MIN(lang_id) FROM core_sys_lang_words) "
                                       "AND word_key IN (%s, %s)",
                                       (f"forums_forum_{forum_id}_rules", f"forums_forum_{forum_id}_rulestitle"))}
        rules = (words.get(f"forums_forum_{forum_id}_rules") or "").strip()
        forum_tag = tag_map.get(forum_id)
        root_source = roots.get(forum_id)
        root_tag = tag_map.get(root_source) if root_source is not None else None
        if not rules or not forum_tag or not root_tag:
            continue
        title = strip_tags(words.get(f"forums_forum_{forum_id}_rulestitle") or "").strip() or "Rules"
        content, _degraded = safe_clean_and_render(rules, content_mode)
        first = src.fetchone("SELECT MIN(start_date) d FROM forums_topics WHERE forum_id=%s AND start_date > 0",
                             (forum_id,))
        created_at = to_datetime(first["d"]) if first and first.get("d") else utc_now()
        user_id = int(admin["id"]) if admin else None
        did = dst_discussion(dst, title, user_id, created_at, sticky=True, locked=True)
        pid = dst_parsed_post(dst, did, 1, user_id, content, created_at)
        dst.update("discussions", {"first_post_id": pid}, "id=%s", (did,))
        dst_attach_new_tags(dst, [(did, root_tag), (did, forum_tag)])
        dst_finalize_discussion(dst, did)
        if mark_read and readers:
            dst.executemany("INSERT INTO `discussion_user` (user_id, discussion_id, last_read_post_number, last_read_at) "
                            "VALUES (%s, %s, 1, %s) ON DUPLICATE KEY UPDATE "
                            "last_read_post_number=VALUES(last_read_post_number), last_read_at=VALUES(last_read_at)",
                            [(u, did, created_at) for u in readers])
        state.put_map("forum-rules", forum_id, did)
        created.append(did)
    checkpoint(dst, state)
    state.mark_phase_done(phase)
    log(f"[{phase}] done: {len(created)} forum(s)' rules as pinned discussions"
        + (f", marked read for {len(readers)} accounts" if created and mark_read else ""))


# ───────────────────────────── phase: recommended replies ──────────────────

def report_recommended_replies(src: MySQLConn, dst: MySQLConn, state: StateStore,
                               post_map: dict[int, int]) -> None:
    """IPS moderators can recommend replies in a topic (core_content_meta, meta_type
    core_FeaturedComments: {"comment": pid, "featured_by": member, "note": ...}); IPS shows them in
    a box at the top of the topic. Flarum has no equivalent (fof/best-answer marks one answer per
    discussion, for Q&A tags), so the reply arrives as an ordinary one. Each is reported, with its
    note and where it ended up, so a moderator can point to it by hand."""
    phase = "recommended-replies"
    if state.phase_is_done(phase) or not src.table_exists("core_content_meta"):
        return
    rows = src.fetchall("SELECT meta_item_id, meta_data FROM core_content_meta "
                        "WHERE meta_type='core_FeaturedComments' AND meta_class LIKE %s ORDER BY meta_id",
                        ("%forums%Topic",))
    n = 0
    for row in rows:
        data = decode_structured(row["meta_data"].decode("utf-8", "replace")
                                 if isinstance(row["meta_data"], (bytes, bytearray)) else row["meta_data"])
        if not isinstance(data, dict):
            continue
        pid = intval_default(data.get("comment"), 0)
        target = post_map.get(pid)
        where = dst.fetchone("SELECT discussion_id, number FROM posts WHERE id=%s", (target,)) if target else None
        flarum = f"/d/{where['discussion_id']}/{where['number']}" if where else None
        note = str(data.get("note") or "").strip()
        state.diagnostic(phase, "warning", "ips_recommended_reply_not_kept",
                         f"IPS topic {row['meta_item_id']}: reply {pid} was recommended"
                         + (f' ("{limit(note, 80)}")' if note else "")
                         + (f"; in Flarum it's an ordinary reply at {flarum}." if flarum
                            else "; the reply itself wasn't migrated."),
                         "post", pid, target,
                         context={"topic": row["meta_item_id"], "note": note or None, "flarum": flarum})
        n += 1
    state.mark_phase_done(phase)
    log(f"[{phase}] done: {n} recommended repl{'y' if n == 1 else 'ies'} reported (Flarum has no equivalent)")


# ──────────────────────── optional phase: topic tags ───────────────────────

def migrate_topic_tags(src: MySQLConn, dst: MySQLConn, state: StateStore,
                        topic_map: dict[int, int],
                        default_colour: str = _DEFAULT_TAG_COLOR,
                        min_count: int = 1) -> list[int]:
    """IPS per-topic tags (`core_tags`) -> Flarum **secondary** tags.

    These are a genuinely separate axis from the forum hierarchy: a real
    forum uses them as free-form labels (`FS`, `WTB`, `SORTED`, `PAST MEET`)
    on top of whichever forum a topic lives in. Flarum models exactly this
    as a secondary tag -- `position IS NULL`, confirmed against
    flarum/tags' own `Tag.ts::isPrimary()` (`position !== null && parent ===
    false`) and `LoadForumTagsRelationship`, which selects primaries with
    `whereNotNull('position')` and secondaries with `whereNull('position')`.
    A discussion carries its forum tag *and* any number of these.

    The one real hazard is slug collision with a forum tag: adopting one
    would silently move the discussion into that category. Every slug
    already in the target (forum tags included, since this runs after
    migrate_tags) is read up front, and a colliding label gets a `-tag`
    suffix rather than being reused.

    `min_count` (--topic-tag-min-count) drops any label used on fewer than
    that many distinct topics *before* a tag row is ever created for it.
    Real necessity, not polish: flarum/tags renders every secondary tag
    (`position IS NULL`) in an unbounded cloud on the /tags page (and, with
    fof/categories, on /categories too) -- no cap, visible to guests, since
    an unrestricted tag has no permission gate of its own (see
    `TagPolicy::can()` -- `is_restricted=0` simply defers, it doesn't
    require login). Real IP.Board tag usage is almost entirely one-off:
    363 of 418 distinct labels in the validated dataset are used on exactly
    one topic. Importing all 418 unfiltered turns that cloud into the exact
    'overwhelming pollution, visible even logged out' the sidebar/tags page
    was reported showing -- filtering here, before a tag row exists at all,
    is the only point that actually prevents it (a `is_restricted=1` row
    would also hide it, but DiscussionPolicy checks *every* tag on a
    discussion, so that would additionally lock the discussion itself
    behind a permission grant nothing else creates -- checked directly
    against `DiscussionPolicy::can()`, not assumed)."""
    phase = "topic-tags"
    if not dst.table_exists("tags") or not dst.table_exists("discussion_tag"):
        warn("Skipping topic tags: target has no `tags`/`discussion_tag` table.")
        return []
    if not src.table_exists("core_tags"):
        warn("Skipping topic tags: source has no `core_tags` table.")
        return []

    rows = src.fetchall(
        "SELECT tag_meta_id, tag_text FROM core_tags "
        "WHERE tag_meta_app='forums' AND COALESCE(TRIM(tag_text),'') <> '' "
        "ORDER BY tag_id"
    )
    # Group by the tag's own text, case-insensitively -- IPS lets the same
    # label be typed with different capitalisation on different topics.
    by_label: dict[str, str] = {}
    relations_by_label: dict[str, set[int]] = {}
    for r in rows:
        label = str(r["tag_text"]).strip()
        discussion_id = topic_map.get(intval_default(r["tag_meta_id"], 0))
        if not label or not discussion_id:
            continue
        key = label.lower()
        by_label.setdefault(key, label)
        relations_by_label.setdefault(key, set()).add(discussion_id)

    below_threshold = [k for k in by_label if len(relations_by_label[k]) < max(min_count, 1)]
    for key in below_threshold:
        state.diagnostic(
            phase, "info", "ips_topic_tag_below_min_count",
            f"Excluded topic tag {by_label[key]!r}: used on "
            f"{len(relations_by_label[key])} topic(s), below --topic-tag-min-count {min_count}.",
        )
        del by_label[key]
        del relations_by_label[key]

    if not by_label:
        log(f"[{phase}] no topic tags to import" +
            (f" ({len(below_threshold)} excluded below --topic-tag-min-count {min_count})"
             if below_threshold else ""))
        state.mark_phase_done(phase)
        return []

    if state.phase_is_done(phase):
        return [t for t in (state.get_map("topic-tag", k) for k in sorted(by_label)) if t]

    taken: set[str] = set()
    for r in dst.fetchall("SELECT slug FROM tags"):
        taken.add(str(r["slug"]).lower())

    tag_ids: list[int] = []
    relations: list[tuple[int, int]] = []
    created = 0
    for key in sorted(by_label):
        label = by_label[key]
        cached = state.get_map("topic-tag", key)
        if cached is None:
            base = slugify(label) or "tag"
            slug = base if base.lower() not in taken else f"{base}-tag"
            suffix = 2
            while slug.lower() in taken:
                slug = f"{base}-tag-{suffix}"
                suffix += 1
            taken.add(slug.lower())
            row = {
                "name": limit(label, 100), "slug": limit(slug, 100),
                "description": "", "color": default_colour,
                "position": None,      # NULL == secondary tag
                "discussion_count": 0,
            }
            if dst.column_exists("tags", "is_restricted"):
                # Unrestricted, so it inherits visibility rather than needing
                # its own group_permission rows the way a forum tag does.
                row["is_restricted"] = 0
            if dst.column_exists("tags", "is_hidden"):
                row["is_hidden"] = 0
            cached = dst.insert("tags", row)
            state.put_map("topic-tag", key, cached)
            created += 1
        tag_ids.append(cached)
        for discussion_id in sorted(relations_by_label[key]):
            relations.append((discussion_id, cached))
        if created and created % 100 == 0:
            checkpoint(dst, state)

    dst_attach_new_tags(dst, relations)
    checkpoint(dst, state)
    state.mark_phase_done(phase)
    excluded_note = f", {len(below_threshold)} excluded below min-count {min_count}" if below_threshold else ""
    log(f"[{phase}] done: {len(tag_ids)} tags ({created} created), {len(relations)} topic links{excluded_note}")
    return tag_ids


# ─────────────────── optional phase: topic subscriptions ───────────────────

def migrate_subscriptions(src: MySQLConn, dst: MySQLConn, state: StateStore,
                           user_map: dict[int, int], topic_map: dict[int, int]) -> None:
    """IPS topic follows (`core_follow`) -> flarum/subscriptions.

    That extension is bundled and default-enabled, and stores a follow as
    `discussion_user.subscription` -- an `enum('follow','ignore')` nullable
    column added by its own 2015 migration. `discussion_user` rows may
    already exist from the read-state phase, so this updates in place rather
    than inserting blindly."""
    phase = "subscriptions"
    if not dst.table_exists("discussion_user"):
        warn("Skipping subscriptions: target has no `discussion_user` table.")
        return
    if not dst.column_exists("discussion_user", "subscription"):
        warn("Skipping subscriptions: `discussion_user.subscription` is missing — enable "
             "flarum/subscriptions (`php flarum extension:enable flarum-subscriptions`) and re-run.")
        return
    if not src.table_exists("core_follow"):
        warn("Skipping subscriptions: source has no `core_follow` table.")
        return
    if state.phase_is_done(phase):
        return

    rows = src.fetchall(
        "SELECT follow_member_id, follow_rel_id FROM core_follow "
        "WHERE follow_app='forums' AND follow_area='topic' ORDER BY follow_id"
    )
    imported = skipped = 0
    for r in rows:
        user_id = user_map.get(intval_default(r["follow_member_id"], 0))
        discussion_id = topic_map.get(intval_default(r["follow_rel_id"], 0))
        if not user_id or not discussion_id:
            state.diagnostic(phase, "info", "ips_follow_unmapped",
                              "Excluded IPS topic follow whose topic or member was not migrated.")
            skipped += 1
            continue
        existing = dst.fetchone(
            "SELECT 1 FROM discussion_user WHERE user_id=%s AND discussion_id=%s",
            (user_id, discussion_id),
        )
        if existing:
            dst.update("discussion_user", {"subscription": "follow"},
                       "user_id=%s AND discussion_id=%s", (user_id, discussion_id))
        else:
            dst.insert_ignore("discussion_user", {
                "user_id": user_id, "discussion_id": discussion_id, "subscription": "follow",
            })
        imported += 1
        if imported % 200 == 0:
            checkpoint(dst, state)
    checkpoint(dst, state)
    state.mark_phase_done(phase)
    log(f"[{phase}] done: {imported} follows, {skipped} skipped")


# ───────────────────────────── phase: best answers ─────────────────────────

# forums_forums.forums_bitoptions (\IPS\forums\Forum::$bitOptions): a Q&A forum, and "solved"
# switched on for moderators; either lets a topic have topic_answered_pid.
_IPS_FORUM_QNA_BITS = 4 | 16


def migrate_best_answers(src: MySQLConn, dst: MySQLConn, state: StateStore, post_map: dict[int, int],
                         topic_map: dict[int, int], tag_map: dict[int, int]) -> None:
    """IPS best answers and solved topics (forums_topics.topic_answered_pid, which both use) ->
    fof/best-answer's discussions.best_answer_post_id. core_solved_index gives the date it was
    solved; who marked it isn't stored by IPS, so best_answer_user_id stays empty. Forums that
    allow answers become Q&A tags (tags.is_qna, mirrored in the fof-best-answer.enabled-tags
    setting the admin page reads). best_answer_notified is set, so nothing is notified now;
    users.best_answer_count is left NULL, which fof/best-answer fills in when first read."""
    phase = "best-answers"
    if not dst.column_exists("discussions", "best_answer_post_id"):
        if src.count("SELECT COUNT(*) c FROM forums_topics WHERE topic_answered_pid > 0"):
            warn("Skipping best answers: fof/best-answer's discussions.best_answer_post_id is not present on the target.")
        return
    if state.phase_is_done(phase):
        return
    solved_at: dict[int, int] = {}
    if src.table_exists("core_solved_index"):
        for r in src.fetchall("SELECT comment_id, solved_date FROM core_solved_index WHERE comment_class=%s",
                              (_IPS_FORUM_POST_CLASS,)):
            solved_at[intval_default(r["comment_id"], 0)] = intval_default(r["solved_date"], 0)
    has_set_at = dst.column_exists("discussions", "best_answer_set_at")
    has_notified = dst.column_exists("discussions", "best_answer_notified")
    imported = skipped = 0
    for r in src.fetchall("SELECT tid, topic_answered_pid FROM forums_topics WHERE topic_answered_pid > 0 ORDER BY tid"):
        discussion_id = topic_map.get(int(r["tid"]))
        answer_pid = int(r["topic_answered_pid"])
        post_id = post_map.get(answer_pid)
        if not discussion_id or not post_id:
            state.diagnostic(phase, "info", "ips_best_answer_unmapped",
                              "Best answer whose topic or post wasn't migrated.", "topic", int(r["tid"]))
            skipped += 1
            continue
        row: dict[str, Any] = {"best_answer_post_id": post_id, "best_answer_user_id": None}
        if has_set_at:
            row["best_answer_set_at"] = to_datetime(solved_at[answer_pid]) if solved_at.get(answer_pid) else None
        if has_notified:
            row["best_answer_notified"] = 1
        dst.update("discussions", row, "id=%s", (discussion_id,))
        imported += 1
        if imported % 500 == 0:
            checkpoint(dst, state)
    qna_tags = sorted({tag_map[int(f["id"])] for f in src.fetchall("SELECT id, forums_bitoptions FROM forums_forums")
                       if intval_default(f["forums_bitoptions"], 0) & _IPS_FORUM_QNA_BITS and int(f["id"]) in tag_map})
    if qna_tags and dst.column_exists("tags", "is_qna"):
        dst.execute(f"UPDATE tags SET is_qna=1 WHERE id IN ({sql_in(len(qna_tags))})", tuple(qna_tags))
        enabled = [str(int(r["id"])) for r in dst.fetchall("SELECT id FROM tags WHERE is_qna=1 ORDER BY id")]
        dst_set_setting(dst, "fof-best-answer.enabled-tags", json.dumps(enabled))
    checkpoint(dst, state)
    state.mark_phase_done(phase)
    log(f"[{phase}] done: {imported} best answers, {len(qna_tags)} Q&A tag(s), {skipped} skipped")


# ───────────────────────────── phase: forum and member follows ─────────────

def migrate_forum_follows(src: MySQLConn, dst: MySQLConn, state: StateStore, user_map: dict[int, int],
                          tag_map: dict[int, int]) -> None:
    """IPS forum follows (core_follow, forums/forum) -> fof/follow-tags' tag_user.subscription
    'follow' (told about new discussions in the tag), whatever the member's IPS notification
    choice, as topic follows are. tag_user rows may already exist, so this upserts."""
    phase = "forum-follows"
    if not src.table_exists("core_follow"):
        return
    rows = src.fetchall("SELECT follow_member_id, follow_rel_id, follow_added FROM core_follow "
                        "WHERE follow_app='forums' AND follow_area='forum' ORDER BY follow_id")
    if not rows:
        return
    if not (dst.table_exists("tag_user") and dst.column_exists("tag_user", "subscription")):
        warn(f"Skipping {len(rows)} forum follow(s): fof/follow-tags' tag_user.subscription is not present on the target.")
        return
    if state.phase_is_done(phase):
        return
    timestamps = dst.column_exists("tag_user", "created_at")
    imported = skipped = 0
    for r in rows:
        user_id = user_map.get(intval_default(r["follow_member_id"], 0))
        tag_id = tag_map.get(intval_default(r["follow_rel_id"], 0))
        if not user_id or not tag_id:
            skipped += 1
            continue
        at = to_datetime(r["follow_added"]) if intval_default(r["follow_added"], 0) > 0 else utc_now()
        cols, vals = ["user_id", "tag_id", "subscription"], [user_id, tag_id, "follow"]
        if timestamps:
            cols += ["created_at", "updated_at"]; vals += [at, at]
        dst.execute(f"INSERT INTO tag_user ({', '.join(cols)}) VALUES ({sql_in(len(cols))}) "
                    f"ON DUPLICATE KEY UPDATE subscription='follow'", tuple(vals))
        imported += 1
        if imported % 500 == 0:
            checkpoint(dst, state)
    checkpoint(dst, state)
    state.mark_phase_done(phase)
    log(f"[{phase}] done: {imported} forum follows, {skipped} skipped")


def migrate_member_follows(src: MySQLConn, dst: MySQLConn, state: StateStore, user_map: dict[int, int]) -> None:
    """IPS member follows (core_follow, core/member) -> ianm/follow-users' user_followers,
    subscription 'follow' (told about the member's new discussions)."""
    phase = "member-follows"
    if not src.table_exists("core_follow"):
        return
    rows = src.fetchall("SELECT follow_member_id, follow_rel_id, follow_added FROM core_follow "
                        "WHERE follow_app='core' AND follow_area='member' ORDER BY follow_id")
    if not rows:
        return
    if not dst.table_exists("user_followers"):
        warn(f"Skipping {len(rows)} member follow(s): ianm/follow-users' user_followers table is not present on the target.")
        return
    if state.phase_is_done(phase):
        return
    has_subscription = dst.column_exists("user_followers", "subscription")
    imported = skipped = 0
    for r in rows:
        follower = user_map.get(intval_default(r["follow_member_id"], 0))
        followed = user_map.get(intval_default(r["follow_rel_id"], 0))
        if not follower or not followed or follower == followed:
            skipped += 1
            continue
        if dst.fetchone("SELECT 1 FROM user_followers WHERE user_id=%s AND followed_user_id=%s", (follower, followed)):
            continue
        at = to_datetime(r["follow_added"]) if intval_default(r["follow_added"], 0) > 0 else utc_now()
        row: dict[str, Any] = {"user_id": follower, "followed_user_id": followed, "created_at": at, "updated_at": at}
        if has_subscription:
            row["subscription"] = "follow"
        dst.insert("user_followers", row)
        imported += 1
        if imported % 500 == 0:
            checkpoint(dst, state)
    checkpoint(dst, state)
    state.mark_phase_done(phase)
    log(f"[{phase}] done: {imported} member follows, {skipped} skipped")


# ───────────────────────────── phase: warnings ─────────────────────────────

def migrate_warnings(src: MySQLConn, dst: MySQLConn, state: StateStore, user_map: dict[int, int],
                     post_map: dict[int, int], content_mode: str) -> None:
    """IPS warnings (core_members_warn_logs) -> fof/moderator-warnings. The public comment, which
    the warned member sees, is the IPS reason's name with the note to the member; the private one
    is the note to moderators. Both are converted like posts (fof/moderator-warnings stores
    formatted content). Strikes are the warning's points while IPS still counts them
    (Warning: no expiry, -1, or an expiry still ahead); fof/moderator-warnings' strikes don't
    expire, so a warning IPS no longer counts comes across with none. A warning given on a forum
    post links to it. Who sees and gives warnings follows IPS's mod_see_warn / mod_can_warn
    (add_moderator_grants())."""
    phase = "warnings"
    if not src.table_exists("core_members_warn_logs"):
        return
    if not dst.table_exists("warnings"):
        if src.count("SELECT COUNT(*) c FROM core_members_warn_logs"):
            warn("Skipping warnings: fof/moderator-warnings' warnings table is not present on the target.")
        return
    if state.phase_is_done(phase):
        return
    reasons: dict[int, str] = {}
    if src.table_exists("core_sys_lang_words"):
        for r in src.fetchall("SELECT word_key, word_default, word_custom FROM core_sys_lang_words "
                              "WHERE lang_id=1 AND word_app='core' AND word_key LIKE 'core\\\\_warn\\\\_reason\\\\_%%'"):
            m = re.fullmatch(r"core_warn_reason_(\d+)", r["word_key"])
            title = strip_tags(r["word_custom"] if r["word_custom"] not in (None, "") else r["word_default"] or "").strip()
            if m and title:
                reasons[int(m.group(1))] = title
    now = int(time.time())
    nullable = dst.fetchone("SELECT IS_NULLABLE n FROM information_schema.columns WHERE table_schema=DATABASE() "
                            "AND table_name='warnings' AND column_name='private_comment'")
    private_empty = None if nullable and nullable["n"] == "YES" else ""
    imported = skipped = 0
    for r in src.fetchall("SELECT * FROM core_members_warn_logs ORDER BY wl_id"):
        warn_id = int(r["wl_id"])
        if state.get_map("warning", warn_id) is not None:
            continue
        user_id = user_map.get(intval_default(r["wl_member"], 0))
        if not user_id:
            state.diagnostic(phase, "info", "ips_warning_member_unmapped",
                              "Warning for a member who wasn't migrated.", "warning", warn_id)
            skipped += 1
            continue
        reason = reasons.get(intval_default(r["wl_reason"], 0))
        public_html = (f"<p><strong>{html_escape(reason, quote=False)}</strong></p>" if reason else "") + (r["wl_note_member"] or "")
        public, _ = safe_clean_and_render(public_html, content_mode)
        private = safe_clean_and_render(r["wl_note_mods"], content_mode)[0] if (r["wl_note_mods"] or "").strip() else None
        expire = intval_default(r.get("wl_expire_date"), 0)
        active = expire in (0, -1) or expire > now
        post_id = None
        if r.get("wl_content_app") == "forums" and r.get("wl_content_module") == "forums-comment":
            post_id = post_map.get(intval_default(r.get("wl_content_id2"), 0))
        at = to_datetime(r["wl_date"]) if intval_default(r["wl_date"], 0) > 0 else utc_now()
        strikes = max(0, intval_default(r["wl_points"], 0)) if active else 0
        if strikes > 5:
            # fof/moderator-warnings accepts 0-5 strikes; more would make the warning uneditable.
            state.diagnostic(phase, "warning", "ips_warning_points_capped",
                              f"IPS warning of {strikes} points stored as 5 strikes, fof/moderator-warnings' maximum.",
                              "warning", warn_id)
            strikes = 5
        row = {"user_id": user_id, "strikes": strikes,
               "public_comment": public, "private_comment": private if private is not None else private_empty,
               "created_at": at, "updated_at": at,
               "created_user_id": user_map.get(intval_default(r["wl_moderator"], 0)), "post_id": post_id}
        target = dst.insert("warnings", row)
        state.put_map("warning", warn_id, target)
        imported += 1
        if imported % 200 == 0:
            checkpoint(dst, state)
    checkpoint(dst, state)
    state.mark_phase_done(phase)
    log(f"[{phase}] done: {imported} warnings, {skipped} skipped")


# ───────────────────────────── phase: birthdays ────────────────────────────

_BIRTHDAY_NO_YEAR = 1904   # a leap year, so 29 February is valid; the age stays hidden


def migrate_birthdays(src: MySQLConn, dst: MySQLConn, state: StateStore, user_map: dict[int, int],
                      public: bool = False) -> None:
    """IPS birthdays (core_members.bday_day/month/year) -> datlechin/flarum-birthdays'
    users.birthday, hidden: only the member (and those who may edit them) sees one. They're
    made public only when IPS's profile_birthday_type was 'public' *and* --public-birthdays asks
    for it (`public`): then the birthday (and the age, when IPS has the year) is shown, and Guests
    get user.viewBirthday, since IPS showed it to everyone. 'private' (only the member and
    admins) and 'none' keep them hidden either way. A birthday without a year is stored with year
    1904 and its age hidden. It's members' personal data, so it's only imported when asked for."""
    phase = "birthdays"
    if not dst.column_exists("users", "birthday"):
        warn("Skipping birthdays: datlechin/flarum-birthdays' users.birthday column is not present on the target.")
        return
    if state.phase_is_done(phase):
        return
    visibility = (ips_setting(src, "profile_birthday_type") or "public").strip()
    shown = visibility == "public" and public
    if visibility == "public" and not public:
        state.diagnostic(phase, "info", "ips_birthdays_public_kept_hidden",
                          "IP.Board showed birthdays to everyone; they're imported hidden. "
                          "--public-birthdays shows them as IP.Board did.")
    show_col = "show_birthday" if dst.column_exists("users", "show_birthday") else (
        "showDobDate" if dst.column_exists("users", "showDobDate") else None)
    age_col = "show_age" if dst.column_exists("users", "show_age") else (
        "showDobYear" if dst.column_exists("users", "showDobYear") else None)
    imported = skipped = 0
    for r in src.fetchall("SELECT member_id, bday_day, bday_month, bday_year FROM core_members "
                          "WHERE bday_month > 0 AND bday_day > 0 ORDER BY member_id"):
        user_id = user_map.get(int(r["member_id"]))
        year = intval_default(r["bday_year"], 0)
        try:
            birthday = datetime(year or _BIRTHDAY_NO_YEAR, int(r["bday_month"]), int(r["bday_day"])).date()
        except ValueError:
            birthday = None
        if not user_id or not birthday:
            skipped += 1
            continue
        row: dict[str, Any] = {"birthday": birthday}
        if show_col:
            row[show_col] = 1 if shown else 0
        if age_col:
            row[age_col] = 1 if shown and year else 0
        dst.update("users", row, "id=%s", (user_id,))
        imported += 1
        if imported % 500 == 0:
            checkpoint(dst, state)
    if shown and imported:
        grant = {"group_id": 2, "permission": "user.viewBirthday"}
        if dst.column_exists("group_permission", "created_at"):
            grant["created_at"] = utc_now()
        dst.insert_ignore("group_permission", grant)
    checkpoint(dst, state)
    state.mark_phase_done(phase)
    log(f"[{phase}] done: {imported} birthdays ({visibility} in IPS, {'shown' if shown else 'hidden'}), {skipped} skipped")


# ───────────────────────────── phase: reports ──────────────────────────────

_IPS_REPORT_OPEN_STATES = ("1", "2")   # Reports\Report: STATUS_NEW, STATUS_OPEN (3 closed, 4 rejected)


def migrate_reports(src: MySQLConn, dst: MySQLConn, state: StateStore, user_map: dict[int, int],
                    post_map: dict[int, int], topic_map: dict[int, int]) -> None:
    """Open IPS reports (core_rc_index status new or under review) -> flarum/flags, one flag per
    member's report (core_rc_reports), on the reported post; a reported topic is flagged on its
    first post. Closed and rejected reports are left out: they're done with. Flarum's flag has a
    fixed set of reasons, so the member's message, with IPS's report type if it had one, goes in
    the free-text detail; a guest's report keeps the guest's name there and has no user.

    Flarum flags only posts, and shows a flag only to someone who can see its post, so reports on
    private messages, members or other IPS apps are listed in the diagnostics report instead.
    Who sees the flags follows IPS's can_view_reports moderator permission (add_moderator_grants())."""
    phase = "reports"
    if not dst.table_exists("flags"):
        warn("Skipping reports: target has no `flags` table (enable flarum/flags, which ships with Flarum).")
        return
    if not (src.table_exists("core_rc_index") and src.table_exists("core_rc_reports")):
        return
    if state.phase_is_done(phase):
        return
    type_titles: dict[int, str] = {}
    if src.table_exists("core_sys_lang_words"):
        for r in src.fetchall("SELECT word_key, word_default, word_custom FROM core_sys_lang_words "
                              "WHERE lang_id=1 AND word_app='core' AND word_key LIKE 'automaticmod\\_types\\_%%'"):
            m = re.fullmatch(r"automaticmod_types_(\d+)", r["word_key"])
            title = strip_tags(r["word_custom"] if r["word_custom"] not in (None, "") else r["word_default"] or "").strip()
            if m and title:
                type_titles[int(m.group(1))] = title
    has_type = src.column_exists("core_rc_reports", "report_type")
    has_guest = src.column_exists("core_rc_reports", "guest_name")
    rows = src.fetchall(
        "SELECT r.id, r.report, r.report_by, r.date_reported, i.class, i.content_id"
        + (", r.report_type" if has_type else "") + (", r.guest_name" if has_guest else "")
        + f" FROM core_rc_reports r JOIN core_rc_index i ON i.id = r.rid"
          f" WHERE i.status IN ({','.join(repr(x) for x in _IPS_REPORT_OPEN_STATES)}) ORDER BY r.id")
    first_posts: dict[int, Optional[int]] = {}
    imported = skipped = 0
    for r in rows:
        report_id = int(r["id"])
        if state.get_map("report", report_id) is not None:
            continue
        content_id = intval_default(r["content_id"], 0)
        post_id: Optional[int] = None
        if r["class"] == _IPS_FORUM_POST_CLASS:
            post_id = post_map.get(content_id)
        elif r["class"] == "IPS\\forums\\Topic":
            # The topic's opening post, from IPS (discussions.first_post_id is only filled in by
            # finalize_counts(), after this phase).
            if content_id not in first_posts:
                row = src.fetchone("SELECT topic_firstpost FROM forums_topics WHERE tid=%s", (content_id,))
                first_posts[content_id] = intval_default(row["topic_firstpost"], 0) if row else None
            post_id = post_map.get(first_posts[content_id] or 0) if topic_map.get(content_id) else None
        else:
            state.diagnostic(phase, "warning", "ips_report_no_flarum_target",
                              f"Open IPS report on {r['class']} {content_id}: Flarum flags only forum "
                              f"posts, so it wasn't carried over. Deal with it in IPS, or note it.",
                              "report", report_id)
            skipped += 1
            continue
        if not post_id:
            state.diagnostic(phase, "info", "ips_report_content_unmapped",
                              "Open IPS report on content that wasn't migrated (hidden or deleted).",
                              "report", report_id)
            skipped += 1
            continue
        detail = " ".join(html_unescape(strip_tags(re.sub(r"<br\s*/?>|</p>", " ", r["report"] or ""))).split())
        type_title = type_titles.get(intval_default(r.get("report_type"), 0)) if has_type else None
        if type_title:
            detail = f"{type_title}: {detail}" if detail else type_title
        reporter = user_map.get(intval_default(r["report_by"], 0))
        guest = (r.get("guest_name") or "").strip() if has_guest else ""
        if not reporter and guest:
            detail = f"Reported by guest {guest}: {detail}" if detail else f"Reported by guest {guest}"
        flag_id = dst.insert("flags", {
            "post_id": post_id, "type": "user", "user_id": reporter, "reason": None,
            "reason_detail": detail or None,
            "created_at": to_datetime(r["date_reported"]) if intval_default(r["date_reported"], 0) > 0 else utc_now(),
        })
        state.put_map("report", report_id, flag_id)
        imported += 1
        if imported % 200 == 0:
            checkpoint(dst, state)
    checkpoint(dst, state)
    state.mark_phase_done(phase)
    log(f"[{phase}] done: {imported} open report(s) as flags, {skipped} skipped")


# ───────────────────────────── phase: notifications ────────────────────────

NOTIFICATION_TYPES = ("quote", "mention", "reaction")
_IPS_FORUM_POST_CLASS = "IPS\\forums\\Topic\\Post"


def migrate_notifications(src: MySQLConn, dst: MySQLConn, state: StateStore,
                          user_map: dict[int, int], post_map: dict[int, int],
                          types: Iterable[str]) -> None:
    """IPS's notifications (`core_notifications`, which IPS prunes after 90 days, so this is
    recent history only) -> Flarum's, with their read state. Checked against every real row:
    a quote or mention notification's item (and sub-item) is the quoting/mentioning post,
    whose text names the recipient, with its author in `extra`; a reaction one's is the
    recipient's own post, and IPS works out who reacted from core_reputation_index, from the
    notification's sent_time up to the next one for the same post.

    - quote    -> flarum/mentions "postMentioned": subject is the recipient's quoted post,
                  found through the post_mentions_post row the posts phase made for the
                  quote; from the quoting post's author; data {replyNumber, discussionId}.
    - mention  -> "userMentioned": subject is the mentioning post; no data.
    - reaction -> fof/reactions "postReacted", one per reaction (IPS groups a post's reactions
                  into one notification; Flarum has one per reactor), data the reaction
                  model as JSON text, as its PostReactedBlueprint stores it. Needs the
                  reactions phase (--with-reactions) for the reaction ids.

    Anything whose recipient, actor or post wasn't migrated is left out (diagnostics)."""
    phase = "notifications"
    types = set(types)
    if not dst.table_exists("notifications"):
        warn("Skipping notifications: target has no `notifications` table.")
        return
    if not src.table_exists("core_notifications"):
        warn("Skipping notifications: source has no `core_notifications` table.")
        return
    if state.phase_is_done(phase):
        return
    reactions: dict[int, str] = {}
    if "reaction" in types:
        if not dst.table_exists("reactions") or not state.phase_is_done("reactions"):
            warn("Skipping reaction notifications: reactions weren't migrated (--with-reactions).")
            types.discard("reaction")
        else:
            for r in dst.fetchall("SELECT * FROM reactions"):
                model = {k: (bool(v) if k == "enabled" else v) for k, v in r.items()}
                reactions[int(r["id"])] = json.dumps(model, default=str)
    has_post_mentions_post = dst.table_exists("post_mentions_post")

    keys = {"quote": "quote", "mention": "mention", "reaction": "new_likes"}
    rows = src.fetchall(
        "SELECT id, `member`, notification_key, item_class, item_id, sent_time, read_time "
        "FROM core_notifications WHERE notification_app='core' AND notification_key IN %s "
        "ORDER BY sent_time, id", ([keys[t] for t in types] or ["-"],))
    imported = skipped = 0

    def add(source_id: str, recipient: int, actor: Optional[int], kind: str, subject: int,
            data: Any, created: datetime, read: Optional[datetime]) -> None:
        nonlocal imported
        target = dst.insert("notifications", {
            "user_id": recipient, "from_user_id": actor, "type": kind, "subject_id": subject,
            "data": json.dumps(data), "created_at": created, "is_deleted": 0, "read_at": read,
        })
        state.put_map("notification", source_id, target)
        imported += 1
        if imported % 200 == 0:
            checkpoint(dst, state)

    def skip(code: str, message: str, source_id: Any) -> None:
        nonlocal skipped
        skipped += 1
        state.diagnostic(phase, "info", code, message, "notification", source_id)

    # For a reaction notification: when the next one for the same post and member starts.
    later: dict[tuple[int, int], list[int]] = {}
    for r in rows:
        if r["notification_key"] == "new_likes":
            later.setdefault((int(r["member"]), int(r["item_id"] or 0)), []).append(int(r["sent_time"] or 0))

    for r in rows:
        nid, key = int(r["id"]), r["notification_key"]
        recipient = user_map.get(intval_default(r["member"], 0))
        post_id = post_map.get(intval_default(r["item_id"], 0))
        created = to_datetime(r["sent_time"])
        read_time = intval_default(r["read_time"], 0)
        read = to_datetime(read_time) if read_time else None
        if r["item_class"] != _IPS_FORUM_POST_CLASS:
            skip("ips_notification_unsupported_item", "Excluded IPS notification about something "
                 "other than a forum post.", nid)
            continue
        if not recipient or not post_id:
            skip("ips_notification_unmapped", "Excluded IPS notification whose member or post "
                 "was not migrated.", nid)
            continue

        if key in ("quote", "mention"):
            if state.get_map("notification", str(nid)) is not None:
                continue
            post = dst.fetchone("SELECT user_id, number, discussion_id FROM posts WHERE id=%s", (post_id,))
            actor = post and post["user_id"]
            if not post or not actor:
                skip("ips_notification_unmapped", "Excluded IPS notification whose author was "
                     "not migrated.", nid)
                continue
            if key == "mention":
                add(str(nid), recipient, actor, "userMentioned", post_id, None, created, read)
                continue
            quoted = dst.fetchall(
                "SELECT m.mentions_post_id FROM post_mentions_post m JOIN posts q ON q.id = m.mentions_post_id "
                "WHERE m.post_id=%s AND q.user_id=%s ORDER BY m.mentions_post_id",
                (post_id, recipient)) if has_post_mentions_post else []
            if not quoted:
                skip("ips_notification_quote_unresolved", "Excluded IPS quote notification whose "
                     "quote didn't migrate as a post mention.", nid)
                continue
            add(str(nid), recipient, actor, "postMentioned", int(quoted[0]["mentions_post_id"]),
                {"replyNumber": int(post["number"]), "discussionId": int(post["discussion_id"])},
                created, read)
            continue

        # Reactions: each reaction to the post from this notification's start to the next one's.
        start = intval_default(r["sent_time"], 0)
        ends = [t for t in later.get((intval_default(r["member"], 0), intval_default(r["item_id"], 0)), [])
                if t > start]
        votes = src.fetchall(
            "SELECT id, member_id, reaction, rep_date FROM core_reputation_index "
            "WHERE app='forums' AND type='pid' AND type_id=%s AND rep_date >= %s AND rep_date < %s "
            "ORDER BY rep_date, id", (intval_default(r["item_id"], 0), start, min(ends) if ends else 2**31))
        for v in votes:
            source_id = f"{nid}:{v['id']}"
            if state.get_map("notification", source_id) is not None:
                continue
            actor = user_map.get(intval_default(v["member_id"], 0))
            reaction_id = state.get_map("reaction", intval_default(v["reaction"], 0))
            if not actor or actor == recipient or reaction_id not in reactions:
                skip("ips_notification_reaction_unmapped", "Excluded a reaction from an IPS "
                     "notification whose reactor or reaction was not migrated.", source_id)
                continue
            rep_date = intval_default(v["rep_date"], 0)
            add(source_id, recipient, actor, "postReacted", post_id, reactions[reaction_id],
                to_datetime(rep_date), read if read_time and rep_date <= read_time else None)

    checkpoint(dst, state)
    state.mark_phase_done(phase)
    log(f"[{phase}] done: {imported} notifications, {skipped} skipped")


# ───────────────────────────── phase: attachments ──────────────────────────

def migrate_attachments(src: MySQLConn, dst: MySQLConn, state: StateStore, args: argparse.Namespace,
                         uploads_root_real: Optional[str], run_tag: str,
                         user_map: dict[int, int],
                         include_hidden: bool = False) -> tuple[dict[int, dict[int, dict]], dict[int, dict]]:
    """Copies every attachment referenced by a selected post into Flarum's
    local file storage and registers it with fof/upload. Returns
    (attachments_by_post_id, file_row_by_attach_id) for the posts phase to
    consume — even when attachment import is disabled/unavailable, the first
    dict is still populated so posts phase can clean up unresolved markup."""
    phase = "attachments"
    rows = src.fetchall(attachments_query(include_hidden))
    attachments_by_post: dict[int, dict[int, dict]] = {}
    unique: dict[int, dict] = {}
    for r in rows:
        attachments_by_post.setdefault(int(r["mapped_post_id"]), {})[int(r["attach_id"])] = r
        unique[int(r["attach_id"])] = r

    can_copy = (not args.skip_attachments and uploads_root_real is not None
                and dst.table_exists("fof_upload_files") and dst.table_exists("fof_upload_file_posts"))
    if not can_copy:
        if not args.skip_attachments and unique:
            warn("Skipping attachment import: needs --uploads-root, --public-path and the fof-upload "
                 "tables (fof_upload_files/fof_upload_file_posts) on the target. Attachment placeholders "
                 "will be removed from post bodies with a note.")
        return attachments_by_post, {}

    log(f"[{phase}] {len(unique)} attachments referenced by selected posts")
    if state.phase_is_done(phase):
        previews: dict[int, dict] = {}
        for attach_id in unique:
            asset = state.get_asset("attachment", attach_id)
            if asset is not None and asset["state"] == "linked" and asset["target_id"]:
                row = dst.fetchone("SELECT * FROM fof_upload_files WHERE id=%s", (asset["target_id"],))
                if row:
                    previews[attach_id] = row
        return attachments_by_post, previews

    files_root = os.path.join(args.public_path, "assets", "files")
    max_bytes = args.max_attachment_mb * 1024 * 1024
    previews = {}
    copied = failed = 0
    anonymous = AnonymousPosts(src).attachments(attachments_by_post)
    for attach_id, row in unique.items():
        try:
            asset = copy_attachment_file(state, run_tag, uploads_root_real, files_root, row, max_bytes)
        except (IpsAssetUnavailable, OSError, RuntimeError) as e:
            state.diagnostic(phase, "warning", "ips_attachment_copy_failed", str(e), "attachment", attach_id)
            failed += 1
            continue
        actor_source = intval_default(row.get("attach_member_id"), 0)
        actor_target = user_map.get(actor_source) if actor_source and attach_id not in anonymous else None
        file_row = insert_fof_upload_file(dst, state, row, asset, actor_target, args.base_url or "", hidden=False)
        previews[attach_id] = file_row
        copied += 1
        if copied % 200 == 0:
            checkpoint(dst, state)
            log(f"[{phase}] {copied}/{len(unique)} attachments copied...")
    checkpoint(dst, state)
    state.mark_phase_done(phase)
    log(f"[{phase}] done: {copied} copied, {failed} failed")
    return attachments_by_post, previews


# ───────────────────────────── phase: posts ────────────────────────────────

def configure_formatting_plugins(dst: MySQLConn) -> None:
    """Switch on the fof/formatting plugins this migration's output depends
    on, and record which of them are available for the renderer.

    Not a migration phase -- it writes two settings and reads nothing from
    the source -- but it has to run before any content is rendered, so it
    sits with the phases in main() rather than inside one of them. Same
    reasoning as setting display_name_driver for --with-nicknames: otherwise
    the migration produces content the forum silently renders in its
    degraded form.

    - MediaEmbed backs the <YOUTUBE>/<VIMEO> tags in _render_inline(). Those
      are emitted unconditionally, because an unknown tag falls through to
      its children and a plain link is a perfectly good degraded form.
    - PipeTables backs <TABLE> in _render_table(). That one is *gated* on
      the extension being here, because its degraded form (every cell in a
      row run together, no separators) is worse than the <CODE> block this
      script falls back to otherwise.
    """
    global _PIPE_TABLES_AVAILABLE, _MEDIA_EMBED_AVAILABLE
    if not dst.table_exists("settings") or not flarum_extension_enabled(dst, "fof-formatting"):
        return
    dst_set_setting(dst, "fof-formatting.plugin.mediaembed", "1")
    dst_set_setting(dst, "fof-formatting.plugin.pipetables", "1")
    _PIPE_TABLES_AVAILABLE = _MEDIA_EMBED_AVAILABLE = True
    require_followup(
        "php flarum cache:clear",
        "fof/formatting's MediaEmbed and PipeTables plugins were switched on so migrated "
        "video and media embeds render as players and migrated tables render as real tables. "
        "Flarum caches its configured text formatter forever, so the settings have no effect "
        "until the cache is cleared.",
    )


def post_edit_marks_source(src: MySQLConn, dst: MySQLConn, user_map: dict[int, int]) -> Optional[dict]:
    """What edit_mark() needs, or None when no post should carry Flarum's "Edited" mark.

    IPS shows a post's "Edited <time> by <name>" line to members only when the post has an
    edit_time, the editor left "show the edit" ticked (append_edit; groups without
    g_append_edit can't untick it), the site's edit_log setting is on, and the post isn't
    anonymous (Content::editLine(); moderators with can_view_editlog see the rest too). Flarum
    shows "Edited" on any post with edited_at, so only posts IPS showed get it. The editor is
    stored by name only (edit_name); it becomes edited_user_id where exactly one member has it."""
    if not (dst.column_exists("posts", "edited_at") and dst.column_exists("posts", "edited_user_id")):
        return None
    if not all(src.column_exists("forums_posts", c) for c in ("edit_time", "append_edit", "edit_name")):
        return None
    if (ips_setting(src, "edit_log") or "0").strip() in ("", "0"):
        return None
    names: dict[str, Optional[int]] = {}
    for r in src.fetchall("SELECT member_id, name FROM core_members WHERE member_id > 0"):
        key = str(r["name"] or "")
        names[key] = None if key in names else user_map.get(int(r["member_id"]))
    return {"names": names}


def edit_mark(post: dict, marks: Optional[dict], anonymous: bool) -> tuple[Optional[datetime], Optional[int]]:
    """(edited_at, edited_user_id) for one IPS post; see post_edit_marks_source(). An anonymous
    post's edit line is hidden from members, and an edit by its author would name them."""
    if marks is None or anonymous:
        return None, None
    edit_time = intval_default(post.get("edit_time"), 0)
    if edit_time <= 0 or not intval_default(post.get("append_edit"), 0):
        return None, None
    return to_datetime(edit_time), marks["names"].get(str(post.get("edit_name") or ""))


class AnonymousPosts:
    """IPS's anonymous posting ("Post anonymously", allowed per group and per forum). IPS blanks
    the post's author itself (Content::setAnonymous() -> changeAuthor() with a guest: author_id 0,
    author_name '') and keeps the real author only in core_anonymous_posts, which this script
    never copies anywhere. A reply is flagged on the post (is_anon -> post_field_t2); a topic on
    the topic (forums_topics.is_anon), which covers its opening post. IPS shows the author as its
    language string post_anonymously_placename ("Anonymous") to everyone, moderators included."""

    def __init__(self, src: MySQLConn):
        self.posts: set[int] = set()
        self.topics: set[int] = set()
        if src.table_exists("core_anonymous_posts"):
            for r in src.fetchall("SELECT anonymous_object_class AS c, anonymous_object_id AS i FROM core_anonymous_posts"):
                if r["c"] == _IPS_FORUM_POST_CLASS:
                    self.posts.add(int(r["i"]))
                elif r["c"] == "IPS\\forums\\Topic":
                    self.topics.add(int(r["i"]))
        if src.column_exists("forums_posts", "post_field_t2"):
            self.posts |= {int(r["pid"]) for r in src.fetchall("SELECT pid FROM forums_posts WHERE post_field_t2=1")}
        if src.column_exists("forums_topics", "is_anon"):
            self.topics |= {int(r["tid"]) for r in src.fetchall("SELECT tid FROM forums_topics WHERE is_anon=1")}
        if self.topics:
            self.posts |= {int(r["topic_firstpost"]) for r in src.fetchall(
                f"SELECT topic_firstpost FROM forums_topics WHERE tid IN ({sql_in(len(self.topics))})",
                tuple(sorted(self.topics))) if r["topic_firstpost"]}
        row = src.fetchone("SELECT word_default, word_custom FROM core_sys_lang_words "
                           "WHERE lang_id=%s AND word_key=%s", (1, "post_anonymously_placename")) \
            if src.table_exists("core_sys_lang_words") else None
        word = (row["word_custom"] if row and row["word_custom"] not in (None, "") else (row or {}).get("word_default"))
        self.label = strip_tags(str(word or "").strip()) or "Anonymous"

    def __bool__(self) -> bool:
        return bool(self.posts or self.topics)

    def covers(self, pid: int, topic_id: int, is_first: bool) -> bool:
        return pid in self.posts or (is_first and topic_id in self.topics)

    def attachments(self, attachments_by_post: dict[int, dict[int, dict]]) -> set[int]:
        """Attachments used in an anonymous post: their uploader would name its author."""
        return {aid for pid, by_id in attachments_by_post.items() if pid in self.posts for aid in by_id}


def post_ip(value) -> Optional[str]:
    """An IPS post's ip_address as Flarum stores it (VARCHAR(45)), or None if it isn't an IP."""
    try:
        return str(ipaddress.ip_address(str(value or "").strip()))
    except ValueError:
        return None


def migrate_posts(src: MySQLConn, dst: MySQLConn, state: StateStore, topic_map: dict[int, int],
                   user_map: dict[int, int], attachments_by_post: dict[int, dict[int, dict]],
                   previews: dict[int, dict], content_mode: str,
                   include_hidden: bool = False, with_post_ip: bool = False) -> dict[int, int]:
    phase = "posts"
    if state.phase_is_done(phase):
        ids = [int(r["pid"]) for r in src.fetchall(post_ids_query(include_hidden))]
        return map_many_int(state, "post", ids)

    has_hidden_at = include_hidden and dst.column_exists("posts", "hidden_at")
    edit_marks = post_edit_marks_source(src, dst, user_map)
    anonymous_posts = AnonymousPosts(src)
    anonymous_count = 0
    with_post_ip = with_post_ip and dst.column_exists("posts", "ip_address") \
        and src.column_exists("forums_posts", "ip_address")
    extra_columns = (("edit_time", "append_edit", "edit_name") if edit_marks is not None else ()) \
        + (("ip_address",) if with_post_ip else ())
    edited = with_ip = 0
    hidden_count = 0
    total = src.count(posts_count_query(include_hidden))
    log(f"[{phase}] {total} source posts selected")
    post_map: dict[int, int] = {}
    counters: dict[int, int] = {}
    imported = skipped = 0

    # Batch inserts instead of one round trip per post: MySQL/MariaDB return
    # the *first* row's auto-increment id from a multi-row INSERT and assign
    # the rest sequentially from there for a single simple-insert statement
    # (verified against MySQL 8.4) —
    # safe because this script is always the sole writer on `dst`. This was
    # the next-largest cost after the double-HTML-parse fix (~20% of
    # posts-phase time, almost all MySQL round-trip overhead).
    batch_size = 500
    batch_rows: list[dict] = []
    # (source_id, attachment file ids, mentioned target user ids), same order as batch_rows
    batch_meta: list[tuple[int, list[int], list[int]]] = []

    # (target_post_id -> (discussion_id, number)) for quote-token resolution
    # (see substitute_quote_tokens()) — a resumed run's earlier posts won't
    # be in it, that function falls back to a direct lookup for those.
    post_target_info: dict[int, tuple[int, int]] = {}
    has_post_mentions_post = dst.table_exists("post_mentions_post")
    has_mentions_created_at = has_post_mentions_post and dst.column_exists("post_mentions_post", "created_at")
    has_post_mentions_user = dst.table_exists("post_mentions_user")
    has_user_mentions_created_at = has_post_mentions_user and dst.column_exists("post_mentions_user", "created_at")

    # checkpoint() commits MySQL before the local state file, on purpose (see
    # its docstring) — so the one interruption scenario that isn't fully
    # self-healing on its own is a crash landing in the small gap *between*
    # those two commits: MySQL keeps a batch that the state file never
    # recorded, so a naive resume would try to insert those posts again.
    # `reconcile` closes that: check a batch against what's actually in the
    # target by its natural key (discussion_id, number) — deterministic and
    # identical every run — and adopt existing ids instead of re-inserting.
    #
    # This has to start True unconditionally and stay on through the first
    # batch of *every* run, not just a detected resume: the crash this
    # guards against can land on a run's very first batch, before state has
    # recorded anything at all, so "does state already have posts mapped"
    # can't distinguish that from a genuinely fresh run — tested by
    # simulating exactly that scenario. Once one whole batch comes back with
    # no matches, we're demonstrably past any such gap and stop checking, so
    # this costs one extra (cheap, bounded) query on a fresh run and nothing
    # for the rest of either a fresh or a resumed one.
    reconcile = True

    def flush_batch() -> None:
        nonlocal reconcile
        if not batch_rows:
            return
        existing: dict[tuple[int, int], int] = {}
        if reconcile:
            pairs = [(row["discussion_id"], row["number"]) for row in batch_rows]
            conditions = " OR ".join(["(discussion_id=%s AND number=%s)"] * len(pairs))
            params = [v for pair in pairs for v in pair]
            for r in dst.fetchall(f"SELECT discussion_id, number, id FROM posts WHERE {conditions}", tuple(params)):
                existing[(r["discussion_id"], r["number"])] = r["id"]
            if not existing:
                reconcile = False

        new_rows, new_row_indexes = [], []
        resolved_ids: list[Optional[int]] = [None] * len(batch_rows)
        for i, row in enumerate(batch_rows):
            key = (row["discussion_id"], row["number"])
            if key in existing:
                resolved_ids[i] = existing[key]
            else:
                new_rows.append(row)
                new_row_indexes.append(i)
        if new_rows:
            first_id = dst.insert_many("posts", new_rows)
            for offset, original_index in enumerate(new_row_indexes):
                resolved_ids[original_index] = first_id + offset

        for i, (batch_source_id, file_ids, mentioned_users) in enumerate(batch_meta):
            target_id = resolved_ids[i]
            state.put_map("post", batch_source_id, target_id)
            post_map[batch_source_id] = target_id
            post_target_info[target_id] = (batch_rows[i]["discussion_id"], batch_rows[i]["number"])
            for file_id in file_ids:
                attach_file_to_post(dst, file_id, target_id)
            # See substitute_user_mention_tokens(): without its row here a mention renders as a
            # deleted user.
            if has_post_mentions_user:
                for user_id in mentioned_users:
                    pivot_row = {"post_id": target_id, "mentions_user_id": user_id}
                    if has_user_mentions_created_at:
                        pivot_row["created_at"] = utc_now()
                    dst.insert_ignore("post_mentions_user", pivot_row)

        # Quote-reference tokens (see quote_ref_placeholder()): only
        # resolvable now that this batch's own posts — and by construction,
        # everything they could legitimately quote, which must already
        # exist — have real target ids. Cheap to skip for the ~80% of posts
        # with no quote at all.
        for i, row in enumerate(batch_rows):
            content = row["content"]
            if "IPSQUOTEREFTOKEN" not in content:
                continue
            target_id = resolved_ids[i]
            new_content, mentioned = substitute_quote_tokens(content, post_map, post_target_info, dst, content_mode)
            if new_content != content:
                dst.update("posts", {"content": new_content}, "id=%s", (target_id,))
            if has_post_mentions_post:
                for mentioned_id in mentioned:
                    pivot_row = {"post_id": target_id, "mentions_post_id": mentioned_id}
                    if has_mentions_created_at:
                        pivot_row["created_at"] = utc_now()
                    dst.insert_ignore("post_mentions_post", pivot_row)

        batch_rows.clear()
        batch_meta.clear()

    conn = src.new_streaming_cursor()
    try:
        with conn.cursor() as cur:
            cur.execute(posts_query(include_hidden, extra_columns))
            for post in cur:
                source_id = int(post["pid"])
                topic_id = int(post["topic_id"])
                discussion_id = topic_map.get(topic_id)

                cached = state.get_map("post", source_id)
                if cached is not None:
                    post_map[source_id] = cached
                    if discussion_id is not None:
                        counters[discussion_id] = counters.get(discussion_id, 0) + 1
                    imported += 1
                    continue
                if not discussion_id:
                    skipped += 1
                    continue

                author_id = intval_default(post.get("author_id"), 0)
                post_attachments = attachments_by_post.get(source_id, {})
                raw_html, inline_used = rewrite_attachment_placeholders(str(post.get("post") or ""), post_attachments)
                target_user_id = None if author_id == 0 else user_map.get(author_id)
                # A guest's post, or a member's that arrives without its author (skipped for a
                # bad email, excluded, or deleted from IPS), keeps the name IPS stored with it.
                prefix_author = None
                is_first = source_id == intval_default(post.get("topic_firstpost"), -1)
                anonymous = anonymous_posts.covers(source_id, topic_id, is_first)
                if anonymous:
                    # IPS has already blanked the author; show its "Anonymous", not "[deleted]".
                    target_user_id = None
                    prefix_author = anonymous_posts.label
                    anonymous_count += 1
                elif target_user_id is None:
                    name = (post.get("author_name") or (post.get("starter_name") if is_first else "") or "").strip()
                    if name:
                        prefix_author = strip_tags(name)
                if author_id != 0 and target_user_id is None and not anonymous:
                    state.diagnostic(phase, "warning", "ips_post_author_unmapped",
                                      "Imported IPS post without its unmapped source author.", "post", source_id)

                number = counters.get(discussion_id, 0) + 1
                counters[discussion_id] = number

                content, degraded = safe_clean_and_render(raw_html, content_mode, prefix_author=prefix_author)
                if degraded:
                    state.diagnostic(phase, "warning", "ips_post_render_recursion_limit",
                                      "Post HTML nested too deeply to render fully; stored as flattened "
                                      "plain text instead.", "post", source_id)
                post_previews = {aid: functools.partial(attachment_markup, previews[aid], content_mode)
                                  for aid in post_attachments if aid in previews}
                if post_previews:
                    content = substitute_attachment_tokens(content, post_previews, inline_used)
                if "IPSATTACHMENTTOKEN" in content:
                    state.diagnostic(phase, "warning", "ips_attachment_markup_unresolved",
                                      "Removed unresolved IPS attachment markup from an imported post.",
                                      "post", source_id)
                    content = _ATTACHMENT_TOKEN_RE.sub("[attachment unavailable]", content)
                # @mentions resolve here, not at flush like quotes: every member is migrated
                # before any post. Only their post_mentions_user rows wait for the post's id.
                mentioned_users: list[int] = []
                if "IPSUSERMENTIONTOKEN" in content:
                    content, mentioned_users = substitute_user_mention_tokens(content, user_map)

                created_at = to_datetime(post.get("post_date"))
                row = {
                    "discussion_id": discussion_id, "number": number,
                    "created_at": created_at, "user_id": target_user_id,
                    "type": "comment", "content": content, "is_private": 0,
                }
                # Every row in a batch carries the same keys (insert_many()).
                if edit_marks is not None:
                    row["edited_at"], row["edited_user_id"] = edit_mark(post, edit_marks, anonymous)
                    edited += row["edited_at"] is not None
                if with_post_ip:
                    # Not for an anonymous post: an IP can identify its author.
                    row["ip_address"] = None if anonymous else post_ip(post.get("ip_address"))
                    with_ip += row["ip_address"] is not None
                if has_hidden_at:
                    # See the topics phase for why the post's own timestamp
                    # stands in for a hide time IPS never recorded. Every row
                    # in a batch carries the key (NULL when visible) so
                    # insert_many()'s column set stays uniform.
                    # queued=2 ("its topic is hidden") is not hidden in its own right:
                    # IPS's topic restore turns it back to 0. Flarum models a hidden
                    # discussion the same way -- discussions.hidden_at alone, its posts
                    # untouched -- and its Restore only clears that. Hiding these posts
                    # too left a restored discussion with comment_count 0 (invisible to
                    # members, ScopeDiscussionVisibility) and an opening post the UI
                    # can't restore (2026-11-07). A queued=2 post in a topic that
                    # isn't hidden (never seen) stays hidden, as IPS would show it.
                    post_state = intval_default(post.get("queued"), 0)
                    post_hidden = post_state == -1 or (
                        post_state == 2 and intval_default(post.get("topic_approved"), 1) != -1)
                    row["hidden_at"] = created_at if post_hidden else None
                    if post_hidden:
                        hidden_count += 1
                        state.diagnostic(
                            phase, "info", "ips_post_imported_hidden",
                            "Imported as a hidden Flarum post — "
                            + ("marked as in a hidden topic, but its topic isn't hidden." if post_state == 2
                               else "hidden by a moderator in IPS."),
                            "post", source_id, context={"topic": topic_id, "state": post_state})
                batch_rows.append(row)
                batch_meta.append((source_id, [int(previews[aid]["id"]) for aid in post_attachments if aid in previews],
                                   mentioned_users))
                imported += 1
                if imported % 1000 == 0:
                    log(f"[{phase}] {imported}/{total} posts...")
                if len(batch_rows) >= batch_size:
                    flush_batch()
                    checkpoint(dst, state)
    finally:
        conn.close()
    flush_batch()
    checkpoint(dst, state)
    state.mark_phase_done(phase)
    log(f"[{phase}] done: {imported} imported, {skipped} skipped"
        + (f" ({hidden_count} imported hidden)" if hidden_count else "")
        + (f"; {edited} marked edited as IPS showed them" if edit_marks is not None else "")
        + (f"; {with_ip} with the poster's IP address" if with_post_ip else "")
        + (f"; {anonymous_count} anonymous, shown as '{anonymous_posts.label}'" if anonymous_count else ""))
    return post_map


# ───────────────────────────── phase: avatars ──────────────────────────────

def migrate_avatars(src: MySQLConn, state: StateStore, user_map: dict[int, int],
                     args: argparse.Namespace, uploads_root_real: Optional[str], run_tag: str,
                     dst: MySQLConn) -> None:
    phase = "avatars"
    if args.skip_avatars:
        return
    if not uploads_root_real or not args.public_path:
        warn("Skipping avatar import: needs --uploads-root and --public-path.")
        return
    if state.phase_is_done(phase):
        return

    avatars_root = os.path.join(args.public_path, "assets", "avatars")
    total = src.count("SELECT COUNT(*) c FROM core_members WHERE member_id > 0 AND pp_photo_type='custom'")
    log(f"[{phase}] {total} custom avatars")
    imported = skipped = 0
    conn = src.new_streaming_cursor()
    try:
        with conn.cursor() as cur:
            cur.execute(
                "SELECT member_id, pp_main_photo, pp_thumb_photo FROM core_members "
                "WHERE member_id > 0 AND pp_photo_type='custom' ORDER BY member_id"
            )
            for member in cur:
                source_id = int(member["member_id"])
                user_id = user_map.get(source_id)
                if not user_id:
                    skipped += 1
                    continue
                relative = (member.get("pp_main_photo") or member.get("pp_thumb_photo") or "").strip()
                if not relative:
                    state.diagnostic(phase, "warning", "ips_avatar_no_path",
                                      "Custom IPS avatar has no source path.", "user", source_id, user_id)
                    skipped += 1
                    continue
                cached = state.get_asset("avatar", source_id)
                if cached is not None and cached["state"] == "finalized":
                    imported += 1
                    continue
                try:
                    import_avatar(state, dst, uploads_root_real, avatars_root, run_tag, user_id, source_id, relative)
                    state.put_asset("avatar", source_id, state="finalized")
                    imported += 1
                except Exception as e:
                    state.diagnostic(phase, "warning", "ips_avatar_failed", str(e), "user", source_id, user_id)
                    skipped += 1
                if imported % 200 == 0:
                    checkpoint(dst, state)
                    log(f"[{phase}] {imported}/{total} avatars...")
    finally:
        conn.close()
    checkpoint(dst, state)
    state.mark_phase_done(phase)
    log(f"[{phase}] done: {imported} imported, {skipped} skipped")


# ───────────────────────────── optional phase: cover photos ─────────────────

# Backdrop's own sizes (CoverStore): the full image at most 1920px wide and 4096px tall, a
# 960px "-sm" copy for hover cards and the member directory.
_BACKDROP_FULL_WIDTH, _BACKDROP_SMALL_WIDTH, _BACKDROP_MAX_HEIGHT = 1920, 960, 4096
# A typical desktop profile header (Backdrop's default height): the box IPS's offset is
# converted for. A member can reframe their cover afterwards.
_BACKDROP_REFERENCE_BOX = (1280, 220)


def backdrop_focus_y(offset: int, width: int, height: int,
                     box: tuple[int, int] = _BACKDROP_REFERENCE_BOX) -> float:
    """IPS's pp_cover_offset -> Backdrop's vertical focal point (a CSS background-position
    percentage over a `background-size: cover` image). IPS stores the offset in the image's own
    pixels, from its top to the top of the visible strip (ips.ui.coverPhoto: the image fills the
    header's width and is moved up by that much). Shown in `box`, the image is scaled by
    max(box_w / width, box_h / height), and y% puts its top y% of (scaled height - box height)
    above the header."""
    box_w, box_h = box
    if width <= 0 or height <= 0:
        return 50.0
    scale = max(box_w / width, box_h / height)
    spare = height * scale - box_h
    if spare <= 0.5:
        return 50.0
    return round(min(100.0, max(0.0, offset * scale / spare * 100)), 2)


def _backdrop_name(ext: str) -> str:
    """A stored name like Backdrop's own (Str::random(20)): not guessable from the member."""
    import secrets
    import string
    alphabet = string.ascii_letters + string.digits
    return "".join(secrets.choice(alphabet) for _ in range(20)) + "." + ext


def _backdrop_small(name: str) -> str:
    stem, dot, ext = name.rpartition(".")
    return f"{stem}-sm{dot}{ext}"


def import_cover_photo(uploads_root_real: str, covers_root: str, relative_path: str) -> tuple[str, Optional[tuple[int, int]]]:
    """Store one IPS cover photo as ernestdefoe/backdrop does (CoverStore::storePath()): WebP
    (GIF if animated), scaled down to fit 1920x4096, plus a 960px-wide "-sm" copy, under
    public/assets/backdrop. Returns the stored name and the source's size. Only an image that
    sniff_mime() confirms is copied; without Pillow it is copied as-is, under the extension of
    what it is, for both sizes."""
    source = source_asset_path(uploads_root_real, relative_path)
    mime = sniff_mime(source, relative_path)
    ext = _AVATAR_EMOJI_IMAGE_EXTENSIONS.get(mime)
    if ext is None:
        raise IpsAssetUnavailable(f"Cover photo {relative_path!r} is not a JPEG/PNG/GIF/WebP image "
                                  f"(sniffed as {mime}); not copied.")
    os.makedirs(covers_root, exist_ok=True)
    try:
        from PIL import Image
    except ImportError:
        name = _backdrop_name(ext)
        for target in (name, _backdrop_small(name)):
            shutil.copyfile(source, os.path.join(covers_root, target))
        return name, None
    with Image.open(source) as img:
        size = img.size
        if getattr(img, "is_animated", False):
            name = _backdrop_name("gif")
            for target in (name, _backdrop_small(name)):
                shutil.copyfile(source, os.path.join(covers_root, target))
            return name, size
        img = img.convert("RGBA" if "A" in img.getbands() or img.mode == "P" else "RGB")
        name = _backdrop_name("webp")
        written = []
        try:
            for target, width in ((name, _BACKDROP_FULL_WIDTH), (_backdrop_small(name), _BACKDROP_SMALL_WIDTH)):
                copy = img.copy()
                copy.thumbnail((width, _BACKDROP_MAX_HEIGHT), Image.LANCZOS)
                path = os.path.join(covers_root, target)
                copy.save(path, format="WEBP", quality=85)
                written.append(path)
        except Exception:
            for path in written:
                os.remove(path)
            raise
        return name, size


def migrate_cover_photos(src: MySQLConn, dst: MySQLConn, state: StateStore, user_map: dict[int, int],
                         public_path: Optional[str], uploads_root_real: Optional[str]) -> None:
    """IPS profile cover photos (core_members.pp_cover_photo, a core_Profile file, and
    pp_cover_offset) -> ernestdefoe/backdrop (users.backdrop_cover and its framing). IPS shows a
    stored cover whatever the member's group (Member::coverPhoto()); the group switch only
    decides who may change theirs, which the permissions phase maps."""
    phase = "cover-photos"
    if not dst.column_exists("users", "backdrop_cover"):
        warn("Skipping cover photos: ernestdefoe/backdrop's users.backdrop_cover column is not present "
             "on the target (install and enable Backdrop first).")
        return
    if not uploads_root_real or not public_path:
        warn("Skipping cover photos: needs --uploads-root and --public-path.")
        return
    if state.phase_is_done(phase) or not src.column_exists("core_members", "pp_cover_photo"):
        return
    covers_root = os.path.join(public_path, "assets", "backdrop")
    rows = src.fetchall("SELECT member_id, pp_cover_photo, pp_cover_offset FROM core_members "
                        "WHERE member_id > 0 AND pp_cover_photo <> '' ORDER BY member_id")
    imported = skipped = 0
    for row in rows:
        source_id = int(row["member_id"])
        user_id = user_map.get(source_id)
        if not user_id:
            skipped += 1
            continue
        cached = state.get_asset("cover", source_id)
        if cached is not None and cached["state"] == "finalized":
            imported += 1
            continue
        try:
            name, size = import_cover_photo(uploads_root_real, covers_root, str(row["pp_cover_photo"]).strip())
        except Exception as e:
            state.diagnostic(phase, "warning", "ips_cover_photo_failed", str(e), "user", source_id, user_id)
            skipped += 1
            continue
        y = backdrop_focus_y(intval_default(row.get("pp_cover_offset"), 0), *size) if size else 50.0
        dst.update("users", {"backdrop_cover": name, "backdrop_x": 50, "backdrop_y": y, "backdrop_zoom": 1},
                   "id=%s", (user_id,))
        state.put_asset("cover", source_id, state="finalized")
        imported += 1
        if imported % 200 == 0:
            checkpoint(dst, state)
    checkpoint(dst, state)
    state.mark_phase_done(phase)
    log(f"[{phase}] done: {imported} imported, {skipped} skipped")


# ───────────────────────────── phase: view counts ───────────────────────────

IPS_TOPIC_CLASS = "IPS\\forums\\Topic"
# michaelbelgium/flarum-discussion-views: see a discussion's view count / its list of viewers.
VIEWS_COUNT_PERMISSION = "discussion.readViewnumber"
VIEWS_LIST_PERMISSION = "discussion.readViewlist"


def migrate_view_counts(src: MySQLConn, dst: MySQLConn, state: StateStore, topic_map: dict[int, int]) -> None:
    """IPS topic view counts (forums_topics.views, shown under each topic's reply count in a
    forum's topic list) -> michaelbelgium/flarum-discussion-views' discussions.view_count.
    IPS counts a view by queueing it (IPS\\Content\\ViewUpdates) and its view_updates task adds
    the queue to `views` later, so rows still waiting in core_view_updates are added here. A
    site that queues them in Redis instead keeps those outside the database: they are lost.
    The extension's per-view log (discussion_views) stays empty; IPS kept no such log.
    Setting a count is idempotent, so a resumed run simply sets it again.

    Permissions, as IPS showed them: the count to everyone who can see the topic list (IPS has
    no switch for it). Guest -- which every user holds -- gets the extension's "view count"
    permission, and because flarum/tags asks a restricted tag for its own copy of a discussion
    permission, every group that may view a tag (tagN.viewForum, from the permissions phase)
    gets tagN.discussion.readViewnumber too. IPS has no list of who viewed a topic, so the
    extension's "view list" permission, which it gives Guests on install, is taken away from
    every group (admins keep it: they bypass permission checks)."""
    phase = "view-counts"
    if not dst.column_exists("discussions", "view_count"):
        warn("Skipping view counts: michaelbelgium/flarum-discussion-views' discussions.view_count "
             "column is not present on the target (install and enable the extension first).")
        return
    if state.phase_is_done(phase):
        return
    # IPS shows a topic list's counts abbreviated ("7.6k views"); the extension can too.
    dst_set_setting(dst, "michaelbelgium-discussionviews.abbr_numbers", "1")
    dst.execute("DELETE FROM group_permission WHERE permission=%s OR permission LIKE %s",
                (VIEWS_LIST_PERMISSION, "tag%." + VIEWS_LIST_PERMISSION))
    dst.execute("DELETE FROM group_permission WHERE permission LIKE %s", ("tag%." + VIEWS_COUNT_PERMISSION,))
    grants = [(2, VIEWS_COUNT_PERMISSION)] + [
        (int(r["group_id"]), r["permission"][:-len("viewForum")] + VIEWS_COUNT_PERMISSION)
        for r in dst.fetchall("SELECT group_id, permission FROM group_permission "
                              "WHERE permission REGEXP '^tag[0-9]+[.]viewForum$'")]
    has_created_at = dst.column_exists("group_permission", "created_at")
    now = utc_now()
    for group_id, permission in grants:
        row = {"group_id": group_id, "permission": permission}
        if has_created_at:
            row["created_at"] = now
        dst.insert_ignore("group_permission", row)
    pending: dict[int, int] = {}
    if src.table_exists("core_view_updates"):
        for r in src.fetchall("SELECT id, COUNT(*) AS n FROM core_view_updates WHERE classname=%s GROUP BY id",
                              (IPS_TOPIC_CLASS,)):
            pending[int(r["id"])] = int(r["n"])
    updated = total = 0
    for r in src.fetchall("SELECT tid, views FROM forums_topics ORDER BY tid"):
        did = topic_map.get(int(r["tid"]))
        if not did:
            continue
        views = max(0, intval_default(r.get("views"), 0)) + pending.get(int(r["tid"]), 0)
        dst.update("discussions", {"view_count": views}, "id=%s", (did,))
        updated += 1
        total += views
        if updated % 500 == 0:
            checkpoint(dst, state)
    checkpoint(dst, state)
    state.mark_phase_done(phase)
    queued = sum(pending.values())
    log(f"[{phase}] done: {updated} discussions, {total} views"
        + (f" ({queued} of them still queued in IPS's core_view_updates)" if queued else ""))


# ───────────────────────────── phase: favicon ───────────────────────────────

def migrate_favicon(dst: MySQLConn, state: StateStore, args: argparse.Namespace) -> None:
    """Sets the forum favicon from a local image file, replicating what
    Flarum's own UploadFaviconController does: resize to 64x64, always
    re-encode as PNG (Flarum has rejected raw .ico uploads since well before
    2.0 — checked directly against the real controller source), store it
    under public/assets/ with the same favicon-<random>.png naming
    convention, and point the `settings.favicon_path` row at the bare
    filename (the flarum-assets disk's root already *is* public/assets/, so
    no path prefix is stored — checked directly against
    DatabaseSettingsRepository/UploadImageController)."""
    if not args.favicon:
        return
    phase = "favicon"
    if state.phase_is_done(phase):
        return
    if not dst.table_exists("settings"):
        warn("Skipping favicon: target has no `settings` table.")
        return
    if not args.public_path:
        warn("Skipping favicon: --public-path is required to place the converted file.")
        return
    if not os.path.isfile(args.favicon):
        warn(f"Skipping favicon: {args.favicon} not found.")
        return
    try:
        from PIL import Image
    except ImportError:
        warn("Skipping favicon: Pillow is not installed. pip install Pillow to set the forum favicon.")
        return
    try:
        img = Image.open(args.favicon)
        img.load()
        img = img.convert("RGBA")
        # Match UploadFaviconController's own resize exactly: fit within
        # 64x64 preserving aspect ratio, but *upsize* if smaller (unlike
        # Image.thumbnail(), which only ever shrinks) -- a typical .ico's
        # largest embedded frame is 48x48 or less, so without this the
        # result would be visibly smaller than what a real upload produces.
        w, h = img.size
        scale = min(64 / w, 64 / h)
        new_size = (max(1, round(w * scale)), max(1, round(h * scale)))
        img = img.resize(new_size, Image.LANCZOS)
    except Exception as e:
        warn(f"Skipping favicon: couldn't read/convert {args.favicon}: {e}")
        return

    existing_row = dst.fetchone("SELECT value FROM settings WHERE `key`=%s", ("favicon_path",))

    filename = f"favicon-{uuid.uuid4().hex[:8]}.png"
    dest_path = os.path.join(args.public_path, "assets", filename)
    os.makedirs(os.path.dirname(dest_path), exist_ok=True)
    img.save(dest_path, format="PNG")

    dst_set_setting(dst, "favicon_path", filename)
    if existing_row:
        old_path = os.path.join(args.public_path, "assets", existing_row["value"])
        if os.path.isfile(old_path):
            os.remove(old_path)
    checkpoint(dst, state)
    state.mark_phase_done(phase)
    log(f"[{phase}] set from {args.favicon} -> assets/{filename}")


# ───────────────────────────── optional phase: mail settings ───────────────

# IPS smtp_protocol -> Flarum mail_encryption. Both mean the same things: IPS's
# Outgoing\Smtp opens "ssl://" for 'ssl' (implicit TLS, usually port 465) and
# sends STARTTLS for 'tls'; Flarum's SmtpDriver uses smtps:// for 'ssl' and
# STARTTLS for 'tls'. 'plain' is IPS's no-encryption value; Flarum's is ''.
_IPS_SMTP_PROTOCOL_TO_FLARUM = {"ssl": "ssl", "tls": "tls", "plain": ""}


def ips_setting(src: MySQLConn, key: str) -> Optional[str]:
    """One IPS setting as \\IPS\\Settings resolves it (Settings.php: an empty
    conf_value falls back to conf_default). None if the row doesn't exist."""
    row = src.fetchone(
        "SELECT conf_value, conf_default FROM core_sys_conf_settings WHERE conf_key=%s", (key,))
    if row is None:
        return None
    value = row.get("conf_value")
    if value is None or value == "":
        value = row.get("conf_default")
    return "" if value is None else str(value)


def migrate_mail_settings(src: MySQLConn, dst: MySQLConn, state: StateStore) -> None:
    """--with-mail-settings: copy IPS's outgoing SMTP settings (host, port,
    encryption, username, password) and its "from" address into Flarum's
    settings, and switch Flarum's mail_driver to smtp. IPS keeps these in
    core_sys_conf_settings as plain text (Outgoing\\Smtp sends smtp_pass
    as-is), so they copy straight across. Only SMTP maps: IPS's 'php' method
    would be Flarum's sendmail-based 'mail' driver, and SendGrid/Postmark are
    API services, so those are left for the admin panel. Never logs the
    username or password."""
    phase = "mail-settings"
    if state.phase_is_done(phase):
        return
    if not src.table_exists("core_sys_conf_settings") or not dst.table_exists("settings"):
        warn("Skipping mail settings: a settings table is missing on the source or target.")
        return

    method = (ips_setting(src, "mail_method") or "").strip().lower()
    if method != "smtp":
        state.diagnostic(phase, "warning", "ips_mail_method_not_smtp",
                         f"IPS sends mail with '{method or 'unset'}', not SMTP; Flarum's mail settings "
                         "were left as they are. Set them in Flarum's admin panel (Email).")
        warn(f"Skipping mail settings: IPS's mail method is '{method or 'unset'}', and only SMTP is "
             "copied. Set Flarum's mail up in its admin panel (Email).")
        state.mark_phase_done(phase)
        return

    host = (ips_setting(src, "smtp_host") or "").strip()
    if not host:
        warn("Skipping mail settings: IPS is set to SMTP but has no SMTP host.")
        state.mark_phase_done(phase)
        return
    protocol = (ips_setting(src, "smtp_protocol") or "plain").strip().lower()
    encryption = _IPS_SMTP_PROTOCOL_TO_FLARUM.get(protocol)
    if encryption is None:
        warn(f"IPS SMTP protocol '{protocol}' isn't one IPS itself uses (plain/tls/ssl); "
             "copying the mail settings with no encryption. Check them in Flarum's admin panel.")
        encryption = ""
    port = (ips_setting(src, "smtp_port") or "").strip()
    from_address = (ips_setting(src, "email_out") or "").strip()

    settings = {
        "mail_driver": "smtp",
        "mail_host": host,
        "mail_port": port,
        "mail_encryption": encryption,
        "mail_username": ips_setting(src, "smtp_user") or "",
        "mail_password": ips_setting(src, "smtp_pass") or "",
        # Verify the mail server's certificate. Flarum (2.0.2+) already does unless this is
        # "0", but its admin switch shows unset as off, and saving it from there would turn
        # verification off. Harmless on 2.0.1, which doesn't have the setting.
        "mail_smtp_verify_peer": "1",
    }
    if from_address:
        settings["mail_from"] = from_address
    for key, value in settings.items():
        dst_set_setting(dst, key, value)
    checkpoint(dst, state)
    state.mark_phase_done(phase)
    log(f"[{phase}] SMTP settings copied (encryption '{encryption or 'none'}', port {port or 'default'}, "
        f"username {'set' if settings['mail_username'] else 'empty'}, "
        f"password {'set' if settings['mail_password'] else 'empty'}, "
        f"from address {'set' if from_address else 'left as it was'}); Flarum now sends real mail")


# ───────────────────────────── optional phase: custom emoji ────────────────

def migrate_custom_emoji(src: MySQLConn, dst: MySQLConn, state: StateStore,
                          uploads_root_real: Optional[str], public_path: Optional[str],
                          prefer_standard: bool = False, keep_custom: Optional[set[str]] = None) -> None:
    """Classic IPS emoticons (`core_emoticons.typed`/`.image`) -> real custom
    emoji through the "flamoji" extension (composer package
    `pianotell/flarum-ext-flamoji`, v2.6.1+ -- the only Flarum
    2.0-compatible package; `custom_emojis` table verified directly against
    its real migration/model: `title`, `text_to_replace`, `path`,
    `category`) -- unlike `guess_emoticon_emoji()`
    (the always-on best-effort Unicode approximation for the common cases),
    this carries the *actual* custom image across and preserves the *exact*
    original shortcode, for every emoticon the source site really has.

    `prefer_standard` (--prefer-standard-emojis): a real site's custom set
    often reinvents shortcodes this script already maps to a standard
    Unicode emoji (e.g. the site this was developed against has both a custom
    ":)" and ":lol:"). When true, any shortcode `guess_emoticon_emoji()`
    already covers is skipped here -- left for the standard Unicode mapping
    to render instead of a custom image -- unless it's in `keep_custom`
    (--keep-custom-emoji), which always migrates the real image regardless.

    Must run before migrate_posts()/migrate_signatures()/
    migrate_private_messages(): it populates _MIGRATED_EMOJI_SHORTCODES,
    which _clean_ips_dom() consults for every post's emoticon `<img>`s.
    Also always repopulates that in-memory set from `core_emoticons` even
    when the phase itself is already done (a resumed run's fresh process has
    an empty module-level dict regardless of what's already in the target
    DB) -- cheap, `core_emoticons` is a tiny table. Checks `state.get_map()`
    per row rather than blindly repopulating from every row, since
    `prefer_standard` means not every row is actually migrated any more.

    `path` follows flarum-flamoji's own documented convention exactly
    (checked directly against its admin UI's own placeholder text,
    `/assets/emojis/batman.png`): a forum-relative path under
    `public/assets/emojis/`, which its `ConfigureTextFormatter` resolves by
    prepending the base URL -- there is no in-app upload endpoint for this
    extension, images are expected to already exist on disk at that path,
    exactly like this phase places them.

    Note on changing `prefer_standard`/`keep_custom` between runs: rows
    already migrated on a prior run stay migrated regardless of what these
    are set to now -- checkpointing here works the same as everywhere else
    in this script, it isn't
    a live filter re-applied retroactively. Delete the state file (or just
    re-run against a fresh target) for a from-scratch choice to take full
    effect.
    """
    phase = "custom-emoji"
    keep_custom_lower = {s.strip().lower() for s in (keep_custom or ())}
    if not src.table_exists("core_emoticons"):
        return
    if not dst.table_exists("custom_emojis"):
        warn("Skipping custom emoji: target has no `custom_emojis` table "
             "(composer require pianotell/flarum-ext-flamoji, then php flarum extension:enable "
             "pianotell-flamoji; or drop --with-custom-emoji).")
        return
    rows = src.fetchall("SELECT id, typed, image FROM core_emoticons ORDER BY id")

    if state.phase_is_done(phase):
        for r in rows:
            source_id = int(r["id"])
            shortcode = (r.get("typed") or "").strip()
            if shortcode and state.get_map("emoticon", source_id) is not None:
                _MIGRATED_EMOJI_SHORTCODES[shortcode] = True
        if _MIGRATED_EMOJI_SHORTCODES:
            # A resumed run skips the work but the operator still has to
            # clear Flarum's formatter cache -- and is arguably *more* likely
            # to need reminding, having not seen the phase run.
            require_followup(
                "php flarum cache:clear",
                f"{len(_MIGRATED_EMOJI_SHORTCODES)} custom emoji exist in `custom_emojis`. Flarum "
                "caches its configured text formatter forever, so until the cache is cleared every "
                "migrated `:shortcode:` renders as plain text rather than its image.",
            )
        return

    if not public_path or not uploads_root_real:
        warn("Skipping custom emoji: --uploads-root and --public-path are required to copy emoticon images.")
        return

    emojis_dir = os.path.join(public_path, "assets", "emojis")
    os.makedirs(emojis_dir, exist_ok=True)
    imported = skipped = 0
    for r in rows:
        source_id = int(r["id"])
        shortcode = (r.get("typed") or "").strip()
        image_rel = (r.get("image") or "").strip()
        if not shortcode or not image_rel:
            skipped += 1
            continue

        cached = state.get_map("emoticon", source_id)
        if cached is not None:
            _MIGRATED_EMOJI_SHORTCODES[shortcode] = True
            imported += 1
            continue

        if prefer_standard and shortcode.lower() not in keep_custom_lower \
                and guess_emoticon_emoji(shortcode) is not None:
            state.diagnostic(phase, "info", "ips_emoticon_prefer_standard",
                              f"Skipped {shortcode!r}: overlaps a standard Unicode mapping, "
                              "preferred over the custom image (--prefer-standard-emojis).")
            skipped += 1
            continue

        try:
            source = source_asset_path(uploads_root_real, image_rel)
        except IpsAssetUnavailable as e:
            state.diagnostic(phase, "warning", "ips_emoticon_unavailable", f"{shortcode}: {e}")
            skipped += 1
            continue

        # The file is served from public/assets as-is, so it must be an image and is named for
        # what it is: the source name's extension isn't trusted (a `.phtml` whose script
        # opener sits past the sniffed bytes would otherwise keep it).
        mime = sniff_mime(source, image_rel)
        image_ext = _AVATAR_EMOJI_IMAGE_EXTENSIONS.get(mime)
        if image_ext is None:
            state.diagnostic(phase, "warning", "ips_emoticon_unsupported_mime", f"{shortcode}: {mime}")
            skipped += 1
            continue

        stem = os.path.splitext(safe_base_name(os.path.basename(image_rel)))[0] or "emoticon"
        basename = f"{stem}.{image_ext}"
        dest = os.path.join(emojis_dir, basename)
        # Basenames were confirmed unique across a real site's
        # ~72-shortcode core_emoticons vocabulary, but a different source
        # site could collide -- guard rather than let one emoticon silently
        # overwrite another's file.
        if os.path.exists(dest) and _sha256_file(dest) != _sha256_file(source):
            root_name, ext = os.path.splitext(basename)
            basename = f"{root_name}-{source_id}{ext}"
            dest = os.path.join(emojis_dir, basename)
        if not os.path.exists(dest):
            shutil.copyfile(source, dest)

        title = re.sub(r"[:()<>=\[\]^_-]+", " ", shortcode).strip() or None
        target_id = dst.insert("custom_emojis", {
            "title": title,
            "text_to_replace": shortcode,
            "path": f"/assets/emojis/{basename}",
            "category": "Migrated",
        })
        state.put_map("emoticon", source_id, target_id)
        _MIGRATED_EMOJI_SHORTCODES[shortcode] = True
        imported += 1
        if imported % 50 == 0:
            checkpoint(dst, state)

    checkpoint(dst, state)
    state.mark_phase_done(phase)
    log(f"[{phase}] done: {imported} imported, {skipped} skipped")
    if imported or _MIGRATED_EMOJI_SHORTCODES:
        # This one is mandatory, not advisory. flamoji's
        # ConfigureTextFormatter reads `custom_emojis` (Emoji::all()) at
        # *formatter-configuration* time, and Flarum caches the whole
        # configured formatter with rememberForever('flarum.formatter')
        # (Formatter::getComponent()). The rows this phase inserts go in
        # behind Flarum's back, so nothing ever calls Formatter::flush() --
        # the cached renderer keeps the emoticon vocabulary it was built
        # with. Every migrated post's <E>:shortcode:</E> then hits the
        # renderer's default branch and comes out as the bare shortcode
        # text, which looks exactly like "the emoji didn't migrate".
        # Confirmed by rendering an unknown <E> through the real library.
        require_followup(
            "php flarum cache:clear",
            f"{imported} custom emoji were written straight into `custom_emojis`. Flarum caches "
            "its configured text formatter forever, so until the cache is cleared every migrated "
            "`:shortcode:` renders as plain text rather than its image.",
        )


# ───────────────────────────── phase: counts ───────────────────────────────

def finalize_counts(dst: MySQLConn, topic_map: dict[int, int], user_map: dict[int, int],
                     tag_map: dict[int, int], extra_tag_ids: Optional[list[int]] = None) -> None:
    log("[counts] finalizing discussion/user/tag aggregates...")
    for i, did in enumerate(topic_map.values(), 1):
        dst_finalize_discussion(dst, did)
        if i % 1000 == 0:
            dst.commit()
    dst_recount_users(dst, list(user_map.values()))
    dst_recount_tags(dst, list(tag_map.values()) + list(extra_tag_ids or []))
    dst.commit()
    log("[counts] done")


# ───────────────────────────── optional phase: reactions ───────────────────

# fof/reactions renders an `emoji`-type reaction by resolving its
# `identifier` through `js/src/common/util/emoji.js`. A previous version of
# this comment claimed that resolves against the separate **`simple-emoji-map`**
# npm package (2,590 shortnames) -- that was checked against the wrong
# vocabulary. The real one is baked directly into fof/reactions' own compiled
# bundle: a codepoint -> [aliases] table inlined in both `js/dist/admin.js`
# and `js/dist/forum.js` (confirmed identical resolver, including the same
# FuzzySet fallback, in both -- this is not admin-only). Anything not an
# exact hit in *that* table falls through to FuzzySet, which is how the
# previous "coy" for Troll ended up rendering a winking face, and -- caught
# only by extracting and diffing that real table against every name below --
# is exactly what was *still* happening for "joy" (Haha) and "rage"
# (Dissapoint/Not amused/Angry) even after that fix: both are real
# simple-emoji-map shortnames but absent from fof/reactions' own bundle, so
# they fuzzy-matched to unrelated names for every real reacting user, not
# just in the admin preview. 18 of the 50 names previously listed here had
# this problem, found by checking against the bundle's full vocabulary.
#
# **Every name below was verified present in that extracted table directly**,
# so none of them take the fuzzy path.
#
# Ordered preference lists, not single names: identifiers must end up unique
# (see pick_reaction_icons), so each concept offers alternatives before the
# generic pool is used.
_REACTION_KEYWORD_ICON = [
    (("dislike", "thumb down", "thumbsdown", "poor form", "downvote", "-1"),
     ["thumbsdown", "-1", "unamused"]),
    (("love", "heart", "adore"), ["heart", "heartpulse"]),
    (("like", "thumb up", "thumbsup", "+1", "agree"), ["thumbsup", "+1", "ok_hand"]),
    (("haha", "lol", "lmao", "funny", "hilarious", "laugh"), ["laugh", "sweat_smile", "grin"]),
    (("wow", "surpris", "amaz", "shock", "astonish"), ["astonished", "exploding_head"]),
    (("sad", "cry", "upset", "sorrow", "tear"), ["cry", "sob"]),
    (("confus", "think", "huh", "puzzl", "unsure"), ["thinking", "confused", "monocle"]),
    (("angry", "mad", "rage", "disappoint", "dissapoint", "annoy", "furious", "not amused"),
     ["angry", "unamused"]),
    (("sick", "spew", "vomit", "gross", "yuck", "nause", "puke"), ["vomiting", "nauseated"]),
    (("troll", "sarcas", "cheek", "trick"), ["clown", "imp"]),
    (("yeah", "yes", "awesome", "epic", "win", "hell"), ["raised_hands", "fire", "muscle"]),
    (("clap", "applau", "bravo", "respect"), ["clap", "pray"]),
    (("cool", "nice", "slick"), ["sunglasses"]),
    (("party", "celebrat", "congrat"), ["tada"]),
    (("thank", "bless", "please"), ["pray", "raised_hands"]),
    (("quiet", "shh", "secret", "hush"), ["zipper_mouth"]),
    (("bore", "yawn", "sleep", "tired"), ["sleeping", "weary"]),
    (("crap", "shit", "poop", "rubbish"), ["poop", "-1"]),
    (("dead", "rip", "kill", "skull"), ["skull", "scream"]),
    (("yum", "tasty", "delicious", "hungry"), ["yum"]),
]

# Used, in order, for a reaction whose title matches nothing and for
# resolving collisions. Every entry verified present in fof/reactions' own
# bundled resolver table (see the comment above _REACTION_KEYWORD_ICON).
_REACTION_ICON_POOL = [
    "+1", "heart", "laugh", "astonished", "thinking", "cry", "angry", "-1",
    "clap", "fire", "tada", "sunglasses", "heartpulse", "eyes", "muscle",
    "raised_hands", "pray", "grin", "confused", "sob",
    "unamused", "imp", "clown", "poop", "skull", "monocle",
    "sleeping", "wave", "ok_hand", "victory",
    "call_me", "hushed", "nauseated", "vomiting",
    "zipper_mouth", "upside_down", "neutral",
    "weary", "scream", "yum", "sweat_smile",
    "exploding_head", "chicken",
]


def reaction_icon_candidates(title: str, value: int) -> list[str]:
    """Ordered emoji-shortname preferences for one source reaction: keyword
    matches on its real title first, then its positive/neutral/negative
    value, then the generic pool."""
    t = (title or "").lower()
    candidates: list[str] = []
    for keywords, icons in _REACTION_KEYWORD_ICON:
        if any(k in t for k in keywords):
            candidates.extend(icons)
    if value > 0:
        candidates.extend(["+1", "heart", "clap"])
    elif value < 0:
        candidates.extend(["-1", "unamused"])
    else:
        candidates.extend(["thinking", "neutral_face"])
    candidates.extend(_REACTION_ICON_POOL)
    seen: set[str] = set()
    return [c for c in candidates if not (c in seen or seen.add(c))]


def pick_reaction_icons(reactions: list[tuple[int, str, int]],
                        unavailable: set[str]) -> dict[int, str]:
    """Assign every source reaction a **distinct** identifier.

    fof/reactions builds its reaction picker as a Flarum `ItemList` keyed by
    the identifier (`PostReactAction.js`: `items.add(reaction.identifier()
    .replace(...), ...)`). Two reactions sharing one therefore collide and
    only the last survives — the row, its name and its votes all still exist
    in the database, but the reaction is invisible and unusable. This is not
    a cosmetic preference: `reactions.identifier` has no unique index (its
    create migration adds none), so nothing at the database level stops the
    duplicate, and the loss only shows up in the rendered picker.

    Keyword matches are applied in a first pass so a reaction with a real
    match isn't pushed onto a generic icon just because a poorer match
    claimed it first.
    """
    assigned: dict[int, str] = {}
    taken = set(unavailable)
    ordered = sorted(reactions, key=lambda r: r[0])
    for pass_matched_only in (True, False):
        for source_id, title, value in ordered:
            if source_id in assigned:
                continue
            candidates = reaction_icon_candidates(title, value)
            if pass_matched_only:
                t = (title or "").lower()
                if not any(any(k in t for k in keywords) for keywords, _ in _REACTION_KEYWORD_ICON):
                    continue
            for candidate in candidates:
                if candidate not in taken:
                    assigned[source_id] = candidate
                    taken.add(candidate)
                    break
    # Every pool entry exhausted (would need 50+ distinct source reactions).
    # A synthetic name still renders — fof/reactions fuzzy-matches an unknown
    # identifier rather than failing — and uniqueness is what actually
    # matters for the picker.
    for source_id, title, value in ordered:
        if source_id not in assigned:
            fallback = f"reaction-{source_id}"
            assigned[source_id] = fallback
            taken.add(fallback)
    return assigned


def reaction_words(src: MySQLConn, ids: list[int]) -> dict[int, str]:
    """Real reaction titles live in core_sys_lang_words as reaction_title_{id}
    — IPS's usual i18n pattern for named entities (see group_words())."""
    if not ids:
        return {}
    keys = [f"reaction_title_{i}" for i in ids]
    rows = src.fetchall(
        f"SELECT word_key, word_default, word_custom FROM core_sys_lang_words "
        f"WHERE lang_id=%s AND word_app='core' AND word_key IN ({sql_in(len(keys))})",
        tuple([1, *keys]),
    )
    out: dict[int, str] = {}
    for r in rows:
        value = r["word_custom"] if r["word_custom"] not in (None, "") else r["word_default"]
        value = (value or "").strip()
        m = re.match(r"^reaction_title_(\d+)$", r["word_key"])
        if value and m:
            out[int(m.group(1))] = strip_tags(value)
    return out


# ─────────────────────────────── plug-ins ───────────────────────────────────

# --plugin FILE loads a Python file that adds behaviour for a site's own Flarum extensions without
# this script knowing them. The file defines register(api) and may `import ipb_to_flarum` for the
# script's helpers (sniff_mime(), checkpoint(), the state file, log()/warn(), diagnostics); that
# import is this running script, not a second copy. A plug-in runs with the script's own rights,
# so load only files you trust. Hooks:
#
#   api.reaction_identifiers(fn): fn(src, dst, state, ctx, reactions) is called once while the
#       reaction set is created; `reactions` is a list of dicts (source_id, name, value, icon:
#       core_reactions.reaction_icon). It returns {source_id: (identifier, type)} for the ones it
#       handles; the rest get emoji as usual.
#   api.add_phase(fn, after=ANCHOR): fn(src, dst, state, ctx) runs right after a built-in phase,
#       under the same reconnect-and-retry handling. It must be resumable like every phase:
#       state.phase_is_done()/mark_phase_done() and checkpoint() in its write loops.
#
# ctx is a PluginContext. Changing these names or signatures breaks plug-ins: keep them stable.

PLUGIN_PHASE_ANCHORS = {
    "reactions": "after --with-reactions' reactions phase (not run without --with-reactions)",
}


@dataclass
class PluginContext:
    args: argparse.Namespace
    uploads_root_real: Optional[str]
    public_path: Optional[str]
    user_map: dict
    post_map: dict


class PluginAPI:
    def __init__(self, source: str):
        self.source = source

    def reaction_identifiers(self, fn: Callable) -> None:
        _PLUGINS["reaction_identifiers"].append(fn)

    def add_phase(self, fn: Callable, after: str) -> None:
        if after not in PLUGIN_PHASE_ANCHORS:
            raise SystemExit(f"Plug-in {self.source}: add_phase(after={after!r}) is not a phase plug-ins "
                             f"can follow; use one of: {', '.join(sorted(PLUGIN_PHASE_ANCHORS))}")
        _PLUGINS["phases"].setdefault(after, []).append(fn)


_PLUGINS: dict[str, Any] = {"reaction_identifiers": [], "phases": {}, "context": None}


def load_plugins(paths: list[str]) -> None:
    """Imports each --plugin file and calls its register(api)."""
    import importlib.util
    # A plug-in's `import ipb_to_flarum` must get this running module (with its settings and
    # globals), not a fresh import of the file.
    sys.modules.setdefault("ipb_to_flarum", sys.modules[__name__])
    for i, path in enumerate(paths or []):
        if not os.path.isfile(path):
            raise SystemExit(f"--plugin {path}: no such file")
        spec = importlib.util.spec_from_file_location(f"ipb_to_flarum_plugin_{i}", path)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        if not callable(getattr(module, "register", None)):
            raise SystemExit(f"--plugin {path}: it defines no register(api)")
        module.register(PluginAPI(os.path.basename(path)))
        log(f"Loaded plug-in {path}")


def run_plugin_phases(after: str, src: MySQLConn, dst: MySQLConn, state: StateStore) -> None:
    for fn in _PLUGINS["phases"].get(after, []):
        with_retries(fn, src, dst, state, _PLUGINS["context"])


def migrate_reactions(src: MySQLConn, dst: MySQLConn, state: StateStore,
                       post_map: dict[int, int], user_map: dict[int, int],
                       uploads_root_real: Optional[str] = None, public_path: Optional[str] = None) -> None:
    phase = "reactions"
    if not dst.table_exists("reactions") or not dst.table_exists("post_reactions"):
        warn("Skipping reactions: fof-reactions tables are not present on the target.")
        return

    # The real, complete, site-specific reaction set — not a hardcoded
    # assumption about IPS's stock defaults. Queried unconditionally (cheap,
    # tiny table) so a resumed run can rebuild reaction_map without needing
    # to remember the id list separately. No `reaction_enabled` filter: a
    # since-disabled reaction can still have real historical votes worth
    # preserving.
    source_reactions = src.fetchall(
        "SELECT reaction_id, reaction_value, reaction_icon, reaction_enabled FROM core_reactions "
        "ORDER BY reaction_position, reaction_id"
    )
    ids = [int(r["reaction_id"]) for r in source_reactions]

    if not state.phase_is_done("reactions-definitions"):
        titles = reaction_words(src, ids)
        reaction_map: dict[int, int] = {}
        pending = [(int(r["reaction_id"]),
                    limit(titles.get(int(r["reaction_id"])) or f"Reaction {r['reaction_id']}", 255),
                    intval_default(r.get("reaction_value"), 0))
                   for r in source_reactions
                   if state.get_map("reaction", int(r["reaction_id"])) is None]
        for r in source_reactions:
            cached = state.get_map("reaction", int(r["reaction_id"]))
            if cached is not None:
                reaction_map[int(r["reaction_id"])] = cached

        # A fresh fof/reactions install seeds six reactions of its own
        # (thumbsup/thumbsdown/laughing/confused/heart/tada, from its create
        # migration). Adopt one when the identifier we want is already
        # sitting there, rather than inserting a second row with the same
        # identifier -- which would collide in the picker exactly the way two
        # migrated reactions would.
        existing = {row["identifier"]: row for row in
                    dst.fetchall("SELECT id, identifier, display FROM reactions")}
        # Reserve identifiers belonging to rows an admin has already
        # customised (a non-NULL display): those are somebody's deliberate
        # choice, so take a different icon rather than repurposing them.
        reserved = {ident for ident, row in existing.items() if row.get("display")}

        # Plug-ins (--plugin) may give some reactions their own identifier and type, e.g. a
        # picture for an extension that can show one; the rest get emoji.
        custom: dict[int, tuple[str, str]] = {}
        if _PLUGINS["reaction_identifiers"] and pending:
            icons = {int(r["reaction_id"]): (r.get("reaction_icon") or "").strip() for r in source_reactions}
            offered = [{"source_id": sid, "name": name, "value": value, "icon": icons.get(sid, "")}
                       for sid, name, value in pending]
            for hook in _PLUGINS["reaction_identifiers"]:
                for sid, pair in (hook(src, dst, state, _PLUGINS["context"], offered) or {}).items():
                    if sid not in custom and any(o["source_id"] == sid for o in offered):
                        custom[int(sid)] = (str(pair[0]), str(pair[1]))
        chosen = pick_reaction_icons([p for p in pending if p[0] not in custom], reserved)
        chosen.update({sid: pair[0] for sid, pair in custom.items()})

        enabled_by_source = {int(r["reaction_id"]): 1 if intval_default(r.get("reaction_enabled"), 1) else 0
                             for r in source_reactions}
        adopted_ids: set[int] = set()
        for source_id, display, _value in pending:
            identifier = chosen[source_id]
            row = {"identifier": identifier, "type": custom[source_id][1] if source_id in custom else "emoji",
                   "enabled": enabled_by_source.get(source_id, 1), "display": display}
            seeded = existing.get(identifier)
            if seeded is not None and not seeded.get("display") and source_id not in custom:
                target_id = int(seeded["id"])
                dst.update("reactions", row, "id=%s", (target_id,))
                adopted_ids.add(target_id)
            else:
                target_id = dst.insert("reactions", row)
            state.put_map("reaction", source_id, target_id)
            reaction_map[source_id] = target_id

        # Whatever seeded defaults are left over aren't part of this forum's
        # reaction set and would otherwise show up in the picker alongside
        # the migrated ones. Disable rather than delete -- reversible from
        # the admin panel, and `PostReactAction.js` skips a reaction with
        # `enabled` false. Deliberately narrow: only rows that were never
        # given a display name and have no votes at all.
        keep = set(reaction_map.values())
        disabled = 0
        for identifier, row in existing.items():
            target_id = int(row["id"])
            if target_id in keep or target_id in adopted_ids or row.get("display"):
                continue
            if dst.count("SELECT COUNT(*) c FROM post_reactions WHERE reaction_id=%s", (target_id,)):
                continue
            dst.update("reactions", {"enabled": 0}, "id=%s", (target_id,))
            disabled += 1
        if disabled:
            state.diagnostic(phase, "info", "fof_reaction_default_disabled",
                              f"Disabled {disabled} unused fof/reactions default reaction(s) that are not "
                              f"part of the source forum's set. Re-enable any of them from Admin → "
                              f"Reactions if you want them.", context={"count": disabled})
        checkpoint(dst, state)
        state.mark_phase_done("reactions-definitions")
    else:
        reaction_map = map_many_int(state, "reaction", ids)

    if state.phase_is_done(phase):
        return
    rows = src.fetchall(
        "SELECT id, member_id, type_id, rep_date, reaction FROM core_reputation_index "
        "WHERE rep_class=%s ORDER BY id",
        ("IPS\\forums\\Topic\\Post",),
    )
    imported = skipped = 0
    for row in rows:
        source_id = int(row["id"])
        if state.get_map("reaction-vote", source_id) is not None:
            imported += 1
            continue
        post_id = post_map.get(int(row["type_id"]))
        user_id = user_map.get(int(row["member_id"]))
        reaction_id = reaction_map.get(int(row["reaction"]))
        if not post_id or not user_id or not reaction_id:
            state.diagnostic(phase, "info", "ips_reaction_unmapped",
                              "Excluded IPS reaction whose post, actor, or definition was not mapped.",
                              "reaction", source_id)
            skipped += 1
            continue
        if dst.fetchone("SELECT 1 FROM post_reactions WHERE post_id=%s AND user_id=%s AND reaction_id IS NOT NULL",
                         (post_id, user_id)):
            state.diagnostic(phase, "warning", "ips_reaction_duplicate",
                              "Excluded duplicate target post/user reaction.", "reaction", source_id, post_id)
            skipped += 1
            continue
        at = to_datetime(max(1, intval_default(row["rep_date"], 1)))
        dst.insert("post_reactions", {"post_id": post_id, "user_id": user_id, "reaction_id": reaction_id,
                                       "created_at": at, "updated_at": at})
        state.put_map("reaction-vote", source_id, 1)
        imported += 1
        if imported % 1000 == 0:
            checkpoint(dst, state)
    checkpoint(dst, state)
    state.mark_phase_done(phase)
    log(f"[{phase}] done: {imported} imported, {skipped} skipped")


# ───────────────────────────── optional phase: polls ────────────────────────

_FOF_POLLS_OPTIONAL_COLUMNS = ("subtitle", "image", "image_alt", "published_at", "poll_group_id")


def migrate_polls(src: MySQLConn, dst: MySQLConn, state: StateStore,
                   post_map: dict[int, int], user_map: dict[int, int]) -> None:
    phase = "polls"
    for table in ("polls", "poll_options", "poll_votes"):
        if not dst.table_exists(table):
            warn("Skipping polls: fof-polls tables are not present on the target.")
            return
    if state.phase_is_done(phase):
        return

    # IPS's "allow voters to change their vote" is a single site-wide setting
    # (core_sys_conf_settings.poll_allow_vdelete, checked in Poll::canVote() --
    # NOT a per-poll column, unlike public_poll/allow_multiple_votes below),
    # so it's read once here rather than per-row. Mirrors \IPS\Settings::
    # __get()'s own resolution exactly (Settings.php: "conf_value === '' ?
    # conf_default : conf_value") -- an empty conf_value means the site never
    # overrode the shipped default, not that the setting is off.
    vdelete_row = src.fetchone(
        "SELECT conf_value, conf_default FROM core_sys_conf_settings WHERE conf_key=%s",
        ("poll_allow_vdelete",),
    ) if src.table_exists("core_sys_conf_settings") else None
    if vdelete_row is not None:
        raw = vdelete_row.get("conf_value") or ""
        effective = raw if raw != "" else (vdelete_row.get("conf_default") or "0")
        allow_change_vote = str(effective).strip() not in ("", "0")
    else:
        allow_change_vote = False

    # Poll::canSeeVoters(): voters are public only while the site setting "Allow public polls?"
    # (poll_allow_public) is on *and* the poll was created public (poll_view_voters). Turning the
    # setting off hides the voters of every poll, so a public flag alone isn't enough. (IPS's
    # moderators with can_see_poll_voters see them anyway; fof/polls has no such permission, so
    # only Flarum admins do.)
    public_allowed = (ips_setting(src, "poll_allow_public") or "0").strip() not in ("", "0") \
        if src.table_exists("core_sys_conf_settings") else True
    rows = src.fetchall("SELECT * FROM core_polls WHERE pid > 0 AND choices NOT IN ('false','0','') ORDER BY pid")
    if not public_allowed and any(intval_default(r.get("poll_view_voters"), 0) for r in rows):
        state.diagnostic(phase, "info", "ips_poll_voters_private_sitewide",
                          "IPS's 'Allow public polls?' setting is off, so no poll's voters were public; "
                          "every poll was imported with private voters, including those created public.")
    imported = votes_imported = skipped = 0
    for sp in rows:
        source_pid = int(sp["pid"])
        if state.get_map("poll-source", source_pid) is not None:
            continue
        topic = src.fetchone("SELECT tid, topic_firstpost, starter_id FROM forums_topics WHERE poll_state=%s",
                              (str(source_pid),))
        if not topic:
            state.diagnostic(phase, "info", "ips_poll_topic_unmapped",
                              "Excluded IPS poll without a source topic.", "poll", source_pid)
            skipped += 1
            continue
        post_id = post_map.get(int(topic["topic_firstpost"]))
        if not post_id:
            state.diagnostic(phase, "info", "ips_poll_post_unmapped",
                              "Excluded IPS poll whose discussion first post was not imported.", "poll", source_pid)
            skipped += 1
            continue
        user_id = user_map.get(intval_default(topic.get("starter_id"), 0))
        questions = decode_structured(sp.get("choices"))
        if not isinstance(questions, dict) or not questions:
            state.diagnostic(phase, "warning", "ips_poll_choices_invalid",
                              "Deferred IPS poll with unavailable or invalid choices.", "poll", source_pid)
            skipped += 1
            continue
        source_votes = src.fetchall("SELECT * FROM core_voters WHERE poll=%s ORDER BY vid", (source_pid,))
        for question_key, question in questions.items():
            if not isinstance(question, dict) or not isinstance(question.get("choice"), dict):
                state.diagnostic(phase, "warning", "ips_poll_question_invalid",
                                  "Deferred invalid IPS poll question.", "poll", source_pid, None,
                                  {"question": str(question_key)})
                continue
            created_at = to_datetime(max(1, intval_default(sp.get("start_date"), 1)))
            close_date = intval_default(sp.get("poll_close_date"), 0)
            if intval_default(sp.get("poll_closed"), 0) and not 0 < close_date <= time.time():
                # Closed by hand (IPS `poll_closed`, which Poll::canVote() checks before any
                # close date): fof/polls has no closed flag, only an end date, so it ends at
                # its last vote (or its start, with none). A future close date would reopen it.
                close_date = max([intval_default(sp.get("start_date"), 0), 1]
                                 + [intval_default(v.get("vote_date"), 0) for v in source_votes])
            end_date = to_datetime(close_date) if close_date > 0 else None
            question_text = limit(str(question.get("question") or sp.get("poll_question") or "Poll"), 255)
            public_poll = public_allowed and bool(intval_default(sp.get("poll_view_voters"), 0))
            poll_row = {
                "question": question_text, "subtitle": None, "image": None, "image_alt": None,
                "post_id": post_id, "user_id": user_id, "end_date": end_date, "published_at": created_at,
                "created_at": created_at, "updated_at": created_at, "vote_count": 0,
                "settings": json.dumps({
                    "public_poll": public_poll,
                    "allow_multiple_votes": bool(question.get("multi")),
                    "max_votes": 0, "hide_votes": False, "allow_change_vote": allow_change_vote,
                }),
                "poll_group_id": None,
            }
            # Some fof/polls versions also have a real `public_poll` column
            # alongside (or instead of) the JSON blob above -- confirmed on a
            # real target: "Field 'public_poll' doesn't have a default value"
            # (NOT NULL, no default). Same column_exists gating as elsewhere.
            if dst.column_exists("polls", "public_poll"):
                poll_row["public_poll"] = public_poll
            # Columns later fof/polls versions added (images, subtitles, poll groups, scheduled
            # publishing): written only where the target has them.
            for column in _FOF_POLLS_OPTIONAL_COLUMNS:
                if column in poll_row and not dst.column_exists("polls", column):
                    del poll_row[column]
            poll_id = dst.insert("polls", poll_row)
            option_map: dict[str, int] = {}
            for option_key, answer in question["choice"].items():
                option_id = dst.insert("poll_options", {
                    "answer": limit(strip_tags(str(answer)), 255), "poll_id": poll_id,
                    "created_at": created_at, "updated_at": created_at, "vote_count": 0, "image_url": None,
                })
                option_map[str(option_key)] = option_id
            seen: set[tuple[int, int]] = set()
            for sv in source_votes:
                voter_id = user_map.get(int(sv["member_id"]))
                if not voter_id:
                    continue
                ballot = decode_structured(sv.get("member_choices"))
                selected = ballot.get(str(question_key), ballot.get(question_key)) if isinstance(ballot, dict) else None
                if isinstance(selected, dict):
                    selected = list(selected.values())
                elif not isinstance(selected, list):
                    selected = [selected]
                for option_key in selected:
                    option_key = str(option_key)
                    if option_key not in option_map:
                        continue
                    key = (voter_id, option_map[option_key])
                    if key in seen:
                        continue
                    seen.add(key)
                    at = to_datetime(max(1, intval_default(sv.get("vote_date"), 1)))
                    dst.insert("poll_votes", {"poll_id": poll_id, "option_id": option_map[option_key],
                                               "user_id": voter_id, "created_at": at, "updated_at": at})
                    votes_imported += 1
            for option_id in option_map.values():
                count = dst.count("SELECT COUNT(*) c FROM poll_votes WHERE option_id=%s", (option_id,))
                dst.update("poll_options", {"vote_count": count}, "id=%s", (option_id,))
            total_votes = dst.count("SELECT COUNT(*) c FROM poll_votes WHERE poll_id=%s", (poll_id,))
            dst.update("polls", {"vote_count": total_votes}, "id=%s", (poll_id,))
            imported += 1
        state.put_map("poll-source", source_pid, 1)
        if imported % 200 == 0:
            checkpoint(dst, state)
    checkpoint(dst, state)
    state.mark_phase_done(phase)
    log(f"[{phase}] done: {imported} polls, {votes_imported} votes, {skipped} skipped")


# ───────────────────────────── optional phase: profile fields ──────────────
#
# Every IPS profile field (core_pfields_data) whose type has a sensible plain
# text form, read from the source rather than a fixed id list: field ids are
# per-site auto-increments, so the PHP importer's hardcoded [2, 3, 5, 6, 7]
# matched only the site it was written against (on this one it silently
# dropped Real name/About Me/Title/Snapchat/Spotify). Answers live in
# core_pfields_content.field_<pf_id>.

# IPS type -> fof/masquerade type (None = masquerade's default free-text field).
# Anything else (Address, Upload, Member, Password, Poll, Rating, Color,
# Codemirror, Ftp, ...) has no plain-text equivalent, or must never be copied
# (Password/Ftp), and is skipped with a diagnostic.
_PROFILE_FIELD_TYPES = {
    "Text": None, "TextArea": None, "Tel": None, "Number": None, "Editor": None, "Date": None,
    "Radio": None, "CheckboxSet": None,
    "Select": "select", "Url": "url", "Email": "email", "YesNo": "boolean", "Checkbox": "boolean",
}


def ips_editor_to_text(value: str) -> str:
    """An IPS Editor field's stored HTML as plain text (fof/masquerade answers
    are plain text): paragraph/line breaks kept as newlines, tags dropped,
    entities decoded. Embedded attachments/images have no text form and go.
    A real parse, not strip_tags(): IPS stores attachment links as
    href="<fileStore.core_Attachment>/...", and the regex stops at that
    token's '>' and leaks the rest of the tag as text."""
    soup = _soup_fragment(value)
    for br in soup.find_all("br"):
        br.replace_with("\n")
    for block in soup.find_all(["p", "div", "li", "h1", "h2", "h3", "h4", "h5", "h6", "blockquote"]):
        block.append("\n")
    lines = [line.strip() for line in soup.get_text().splitlines()]
    return re.sub(r"\n{3,}", "\n\n", "\n".join(lines)).strip()


def ips_profile_value(field: dict, raw: Any) -> str:
    """One stored IPS answer as the text IPS itself would display, following
    \\IPS\\CustomField::displayValue(): Select values are indexes into
    pf_content's option list when they match one (with a blank option
    prepended for a non-required single select, so a stored '0' there means
    "no answer"), otherwise the stored label as-is; everything else is shown
    as stored, HTML-escaped without double-encoding -- i.e. IPS stores
    Text/TextArea values already entity-escaped, hence the unescape here."""
    value = "" if raw is None else str(raw)
    ips_type = field.get("pf_type")
    if ips_type == "Editor":
        return ips_editor_to_text(value)
    if ips_type == "Date":
        stamp = intval_default(value, 0)
        return to_datetime(stamp).strftime("%Y-%m-%d") if stamp > 0 else ""
    if ips_type in ("Select", "CheckboxSet"):
        options = decode_structured(field.get("pf_content"))
        options = list(options.values()) if isinstance(options, dict) else (options if isinstance(options, list) else [])
        multiple = ips_type == "CheckboxSet" or intval_default(field.get("pf_multiple"), 0) == 1
        if ips_type == "Select" and not intval_default(field.get("pf_not_null"), 0) and not multiple:
            options = [""] + options
        def label(v: str) -> str:
            return str(options[int(v)]) if v.isdigit() and int(v) < len(options) else v
        if multiple:
            value = ", ".join(l for l in (label(v.strip()) for v in value.split(",")) if l)
        else:
            value = label(value.strip())
    return html_unescape(strip_tags(value)).strip()


def ips_profile_fields(src: MySQLConn) -> list[dict]:
    """core_pfields_data in IPS display order (group order, then position)."""
    group_order = {}
    if src.table_exists("core_pfields_groups"):
        group_order = {int(g["pf_group_id"]): intval_default(g.get("pf_group_order"), 0)
                       for g in src.fetchall("SELECT * FROM core_pfields_groups")}
    fields = src.fetchall("SELECT * FROM core_pfields_data")
    return sorted(fields, key=lambda f: (group_order.get(int(f.get("pf_group_id") or 0), 0),
                                         intval_default(f.get("pf_position"), 0), int(f["pf_id"])))


def migrate_profile_fields(src: MySQLConn, dst: MySQLConn, state: StateStore,
                           group_map: dict[int, int],
                           member_mod_groups: Optional[dict[int, int]] = None) -> Optional[dict[int, dict]]:
    """Returns {IPS pf_id: {"target": masquerade field id, "field": IPS row}}.

    Phase is "-v2" so a state file from the old hardcoded-id version picks up
    the fields it skipped on a re-run; fields it already mapped are left as
    they are (an admin may have edited them since)."""
    phase = "profile-fields-v2"
    for table in ("fof_masquerade_fields", "fof_masquerade_answers"):
        if not dst.table_exists(table):
            warn("Skipping profile fields: fof-masquerade tables are not present on the target.")
            return None
    fields = ips_profile_fields(src)
    if state.phase_is_done(phase):
        mapped = map_many_int(state, "profile-field", [int(f["pf_id"]) for f in fields])
        return {int(f["pf_id"]): {"target": mapped[int(f["pf_id"])], "field": f}
                for f in fields if int(f["pf_id"]) in mapped}

    source_ids = [int(f["pf_id"]) for f in fields]
    names, descriptions = profile_field_words(src, source_ids)
    has_restricted = dst.column_exists("fof_masquerade_fields", "is_restricted")
    # IPS shows 'staff'/'owner' fields to admins and moderators; Flarum admins
    # see restricted masquerade fields anyway, so grant the view permission to
    # the migrated IPS moderator groups (the one merged into Admin needs nothing).
    moderators = ips_moderator_rows(src, group_map, member_mod_groups)
    moderator_groups = sorted({m["group"] for m in moderators})
    has_created_at = dst.column_exists("group_permission", "created_at")

    def grant(group_id: int, permission: str) -> None:
        perm = {"group_id": group_id, "permission": permission}
        if has_created_at:
            perm["created_at"] = utc_now()
        dst.insert_ignore("group_permission", perm)

    # fof/masquerade seeds no permissions at all, so without these only admins
    # could see migrated answers or fill in their own. IPS's equivalents are
    # per-group: g_mem_info (view member profiles), g_edit_profile (edit your
    # own), and the can_modify_profiles moderator ability (edit anyone's;
    # included in the sitewide '*'). masquerade's edit-others endpoint also
    # asserts view-profile, so that goes with it.
    for group in src.fetchall("SELECT * FROM core_groups"):
        source_group_id = int(group["g_id"])
        if group_map.get(source_group_id) in (None, 1):
            continue
        if intval_default(group.get("g_mem_info"), 0):
            grant(group_map[source_group_id], "fof.masquerade.view-profile")
        if intval_default(group.get("g_edit_profile"), 0):
            grant(group_map[source_group_id], "fof.masquerade.have-profile")
    for mod in moderators:
        perms = (mod.get("perms") or "").strip()
        decoded = decode_structured(perms) if perms != "*" else None
        if perms == "*" or (isinstance(decoded, dict) and decoded.get("can_modify_profiles")):
            grant(mod["group"], "fof.masquerade.view-profile")
            grant(mod["group"], "fof.masquerade.edit-others-profile")
    has_bio = False
    field_map: dict[int, dict] = {}
    for sort, field in enumerate(fields):
        source_id = int(field["pf_id"])
        ips_type = str(field.get("pf_type") or "")
        if ips_type not in _PROFILE_FIELD_TYPES:
            state.diagnostic(phase, "warning", "ips_profile_field_type_unsupported",
                              f"Skipped IPS profile field {source_id} "
                              f"({names.get(source_id) or 'unnamed'}): type {ips_type!r} has no "
                              f"fof/masquerade equivalent.", "profile-field", source_id)
            continue
        visibility = str(field.get("pf_member_hide") or "all")
        restricted = visibility != "all"
        if restricted and not has_restricted:
            state.diagnostic(phase, "warning", "ips_profile_field_restricted_unsupported",
                              f"Skipped IPS profile field {source_id} ({names.get(source_id) or 'unnamed'}): "
                              f"IPS hides it from members ({visibility!r}) and this fof/masquerade has no "
                              f"is_restricted column (needs 3.0+), so importing it would make it public.",
                              "profile-field", source_id)
            continue
        existing = state.get_map("profile-field", source_id)
        if existing:
            field_map[source_id] = {"target": existing, "field": field}
            continue

        field_type = _PROFILE_FIELD_TYPES[ips_type]
        validation = None
        if field_type == "select":
            options = decode_structured(field.get("pf_content"))
            option_values = list(options.values()) if isinstance(options, dict) else (options if isinstance(options, list) else None)
            if intval_default(field.get("pf_multiple"), 0) or not option_values \
                    or any("," in str(o) for o in option_values):
                field_type = None
            else:
                validation = "in:" + ",".join(str(o) for o in option_values)
        # fof/masquerade shows one on_bio field in place of the user's bio:
        # IPS's free-form "About Me"-style field is the Editor-type one.
        on_bio = ips_type == "Editor" and not has_bio and not restricted
        has_bio = has_bio or on_bio
        now = utc_now()
        row = {
            "name": limit(names.get(source_id) or f"Profile field {source_id}", 255),
            "description": limit(descriptions.get(source_id) or "", 255),
            "required": 0, "validation": validation, "prefix": None, "icon": None,
            "sort": sort, "on_bio": 1 if on_bio else 0,
            "type": field_type, "created_at": now, "updated_at": now, "deleted_at": None,
        }
        if has_restricted:
            row["is_restricted"] = 1 if restricted else 0
        target_id = dst.insert("fof_masquerade_fields", row)
        if restricted:
            grant_groups = moderator_groups if visibility in ("staff", "owner") else []
            for group_id in grant_groups:
                grant(group_id, f"fof-masquerade.field{target_id}.view")
            state.diagnostic(phase, "info", "ips_profile_field_restricted",
                              f"IPS profile field {source_id} ({row['name']}) is visible only to "
                              f"{'its owner and staff' if visibility == 'owner' else 'staff' if visibility == 'staff' else 'admins'}"
                              f" in IPS; imported as a restricted field visible to admins"
                              f"{' and ' + str(len(grant_groups)) + ' moderator group(s)' if grant_groups else ''}.",
                              "profile-field", source_id, target_id,
                              context={"visibility": visibility, "groups": grant_groups})
        state.put_map("profile-field", source_id, target_id)
        field_map[source_id] = {"target": target_id, "field": field}
    checkpoint(dst, state)
    state.mark_phase_done(phase)
    log(f"[{phase}] done: {len(field_map)} fields")
    return field_map


def migrate_profile_answers(src: MySQLConn, dst: MySQLConn, state: StateStore,
                             user_map: dict[int, int], field_map: Optional[dict[int, dict]]) -> None:
    phase = "profile-answers-v2"
    if not field_map or state.phase_is_done(phase):
        return
    columns = {c for c in field_map if src.column_exists("core_pfields_content", f"field_{c}")}
    conn = src.new_streaming_cursor()
    imported = 0
    try:
        with conn.cursor() as cur:
            cur.execute("SELECT * FROM core_pfields_content ORDER BY member_id")
            for row in cur:
                user_id = user_map.get(int(row["member_id"]))
                if not user_id:
                    continue
                for source_field_id in columns:
                    entry = field_map[source_field_id]
                    value = ips_profile_value(entry["field"], row.get(f"field_{source_field_id}"))
                    if not value:
                        continue
                    # fof/masquerade renders a url-type answer straight into an
                    # href, unfiltered: only http(s) gets in (security boundary,
                    # same rule as sanitize_html()'s emitted links).
                    if entry["field"].get("pf_type") == "Url" \
                            and not value.lower().startswith(("http://", "https://")):
                        state.diagnostic(phase, "warning", "ips_profile_url_rejected",
                                          f"Dropped a non-http(s) value for IPS profile field "
                                          f"{source_field_id} on member {row['member_id']}.",
                                          "member", row["member_id"])
                        continue
                    now = utc_now()
                    dst.insert_ignore("fof_masquerade_answers", {
                        "field_id": entry["target"], "user_id": user_id, "content": value,
                        "created_at": now, "updated_at": now,
                    })
                    imported += 1
                    if imported % 1000 == 0:
                        checkpoint(dst, state)
    finally:
        conn.close()
    checkpoint(dst, state)
    state.mark_phase_done(phase)
    log(f"[{phase}] done: {imported} answers")


# ───────────────────────────── phase: member preferences ───────────────────

# IPS notification keys -> (the first key of the IPS setting it belongs to, Flarum notification
# types). IPS's settings page groups keys under one setting (core extensions/core/Notifications:
# Content, MyStuff, Messenger), and Member::notificationsConfiguration() falls back to that first
# key's choice for a key the member has no row for. A new_private_message notification is sent for
# every message, replies included (Messenger\Message::sendNotifications()).
_IPS_NOTIFICATION_TYPES = {
    "new_comment": ("new_content", ("newPost",)),
    "mention": ("quote", ("userMentioned",)),
    "quote": ("quote", ("postMentioned",)),
    "new_likes": ("new_likes", ("postReacted", "postLiked")),
    "new_private_message": ("new_private_message",
                            ("byobuPrivateDiscussionCreated", "byobuPrivateDiscussionReplied")),
    "private_message_added": ("new_private_message", ("byobuPrivateDiscussionAdded",)),
}


def _ips_set(value: Any) -> set[str]:
    return {v for v in str(value or "").split(",") if v}


def ips_notification_opt_outs(choices: dict[str, Optional[str]], defaults: dict[str, dict]) -> dict[str, bool]:
    """The Flarum notification preferences to switch off for one member: only what they switched
    off in IPS, never anything on. `choices` is their core_notification_preferences rows (key ->
    'email,inline' set), `defaults` core_notification_defaults by key. As
    Member::notificationsConfiguration(): their row (or the first key of the same setting) minus
    the disabled methods applies when the default is editable, else the default. A method the
    default had on and their choice hasn't is off; a choice with nothing left switches off every
    method they could choose (on-site and email)."""
    off: dict[str, bool] = {}
    for key, (first, types) in _IPS_NOTIFICATION_TYPES.items():
        d = defaults.get(key)
        if not d or not intval_default(d.get("editable"), 1):
            continue
        disabled = _ips_set(d.get("disabled"))
        if key in choices and choices[key] is not None:
            chosen = _ips_set(choices[key]) - disabled
        elif first != key and choices.get(first) is not None and _ips_set(choices[first]) - disabled:
            chosen = _ips_set(choices[first]) - disabled
        else:
            continue
        default = _ips_set(d.get("default"))
        # A disabled method isn't the member's to choose (the messenger's on-site one: IPS's inbox
        # badge does that job), so it's left at Flarum's default.
        methods = {m for i, m in (("inline", "alert"), ("email", "email"))
                   if i not in disabled and i not in chosen and (i in default or not chosen)}
        for t in types:
            for m in sorted(methods):
                off[f"notify_{t}_{m}"] = False
    return off


def migrate_member_preferences(src: MySQLConn, dst: MySQLConn, state: StateStore,
                               user_map: dict[int, int]) -> None:
    """Two per-member IPS choices with a Flarum twin, each written only when its target is there:

    - members_disable_pm 1 (the member switched their messenger off) -> fof/byobu's
      users.blocks_byobu_pd: nobody can start a private discussion with them, except holders of
      startPrivateDiscussionWithBlockers (IPS lets moderators through; add_private_message_grants()).
      2 (a moderator took messaging away) blocks incoming PMs too, but byobu can't stop the member
      sending, so it's reported.
    - auto_track {"content": 1} / {"comments": 1} (follow topics I start / reply to; an older
      bare number is the comments switch, Member::$auto_follow) ->
      flarum/subscriptions' followAfterCreate / followAfterReply preferences. Its "method" (how
      often to notify) has no twin: a Flarum follow always notifies.
    - Notification choices (core_notification_preferences) -> notify_<type>_alert/_email
      preferences, opt-outs only (ips_notification_opt_outs()): followed-topic replies,
      mentions, quotes, likes and PMs a member switched off in IPS stay off; everything else
      keeps Flarum's defaults."""
    phase = "member-preferences"
    if state.phase_is_done(phase):
        return
    blocks = dst.column_exists("users", "blocks_byobu_pd")
    has_prefs = dst.column_exists("users", "preferences")
    follows = has_prefs and dst.column_exists("discussion_user", "subscription")
    if not (blocks or has_prefs):
        state.mark_phase_done(phase)
        return
    # Members' notification choices, by member: only those who changed something have rows.
    choices: dict[int, dict[str, Optional[str]]] = {}
    defaults: dict[str, dict] = {}
    if has_prefs and src.table_exists("core_notification_preferences") and src.table_exists("core_notification_defaults"):
        defaults = {r["notification_key"]: r for r in src.fetchall(
            "SELECT notification_key, `default`, disabled, editable+0 AS editable FROM core_notification_defaults")}
        for r in src.fetchall("SELECT member_id, notification_key, preference FROM core_notification_preferences"):
            choices.setdefault(int(r["member_id"]), {})[r["notification_key"]] = r["preference"]
    cols = ["member_id"] + [c for c, on in (("members_disable_pm", blocks), ("auto_track", follows))
                            if on and src.column_exists("core_members", c)]
    blocked = follow_n = pm_restricted = opted_out = 0
    for row in src.fetchall(f"SELECT {', '.join(cols)} FROM core_members WHERE member_id > 0 ORDER BY member_id"):
        user_id = user_map.get(int(row["member_id"]))
        if not user_id:
            continue
        disable_pm = intval_default(row.get("members_disable_pm"), 0)
        if blocks and disable_pm in (1, 2):
            dst.update("users", {"blocks_byobu_pd": 1}, "id=%s", (user_id,))
            blocked += 1
            if disable_pm == 2:
                pm_restricted += 1
                state.diagnostic(phase, "warning", "ips_member_messenger_restricted",
                                  "A moderator had taken this member's messaging away in IPS. Flarum "
                                  "blocks PMs to them, but they can still start them.",
                                  "user", int(row["member_id"]))
        raw = str(row.get("auto_track") or "") if follows else ""
        # Member::$auto_follow: JSON since 4.0; an older bare number is the "replies" switch.
        track = decode_structured(raw) if raw.startswith("{") else ({"comments": raw} if raw.strip() else None)
        prefs: dict[str, bool] = {}
        if isinstance(track, dict):
            prefs = {k: True for k, key in (("followAfterCreate", "content"), ("followAfterReply", "comments"))
                     if intval_default(track.get(key), 0)}
            follow_n += bool(prefs)
        off = ips_notification_opt_outs(choices.get(int(row["member_id"]), {}), defaults) if defaults else {}
        opted_out += bool(off)
        prefs.update(off)
        if prefs:
            current = dst.fetchone("SELECT preferences FROM users WHERE id=%s", (user_id,))
            try:
                merged = json.loads(current["preferences"]) if current and current.get("preferences") else {}
            except (ValueError, TypeError):
                merged = {}
            if not isinstance(merged, dict):
                merged = {}
            merged.update(prefs)
            dst.update("users", {"preferences": json.dumps(merged)}, "id=%s", (user_id,))
    checkpoint(dst, state)
    state.mark_phase_done(phase)
    log(f"[{phase}] done: {blocked} member(s) blocking PMs ({pm_restricted} restricted by a moderator), "
        f"{follow_n} auto-following topics, {opted_out} with notifications switched off")


# ───────────────────────────── optional phase: ignored users ───────────────

def ips_member_can_be_ignored(member: dict, groups: dict[int, dict], mod_perms: dict[tuple[str, int], str]) -> bool:
    """Member::canBeIgnored() for one member, with the ignore system on: not when any of their
    groups has gbw_cannot_be_ignored, nor when they moderate (themselves or through a group)
    without can_moderator_be_ignored."""
    ids = member_group_ids(member)
    if any(intval_default(groups.get(g, {}).get("g_bitoptions"), 0) & IPS_GBW_CANNOT_BE_IGNORED for g in ids):
        return False
    rows = [mod_perms[k] for k in [("m", int(member["member_id"]))] + [("g", g) for g in ids] if k in mod_perms]
    if rows and all(ips_moderator_unignorable(p) for p in rows):
        return False
    return True


def migrate_ignored_users(src: MySQLConn, dst: MySQLConn, state: StateStore, user_map: dict[int, int]) -> None:
    """IPS ignore lists (core_ignored_users) -> fof/ignore-users' ignored_user. IPS ignores per
    kind: posts (ignore_topics), messages, signatures, mentions. fof/ignore-users has one switch
    that collapses the member's posts and refuses new PMs from them, so a row that ignored posts or
    messages is imported (and gains the other); one that ignored only signatures or mentions, or
    nothing, is not. Rows IPS wasn't honouring (ignore system off, or the member can't be ignored:
    Member::isIgnoring()) are skipped."""
    phase = "ignored-users"
    if not dst.table_exists("ignored_user"):
        warn("Skipping ignore lists: fof/ignore-users' ignored_user table is not present on the target.")
        return
    if state.phase_is_done(phase) or not src.table_exists("core_ignored_users"):
        return
    rows = src.fetchall("SELECT ignore_owner_id, ignore_ignore_id, ignore_topics, ignore_messages, "
                        "ignore_signatures, ignore_mentions FROM core_ignored_users ORDER BY ignore_id")
    if not ips_ignore_system_on(src):
        if rows:
            state.diagnostic(phase, "warning", "ips_ignore_system_off",
                              f"IPS's ignore system is switched off, so its {len(rows)} ignore-list entries had no "
                              f"effect there; none were imported, and Members got 'Can not be ignored'.",
                              context={"rows": len(rows)})
        state.mark_phase_done(phase)
        log(f"[{phase}] done: ignore system off in IPS; {len(rows)} entries not imported")
        return
    groups = {int(g["g_id"]): g for g in src.fetchall("SELECT g_id, g_bitoptions FROM core_groups")}
    mod_perms = {(str(m["type"]), int(m["id"])): m.get("perms")
                 for m in src.fetchall("SELECT type, id, perms FROM core_moderators")}
    members = {int(m["member_id"]): m for m in src.fetchall(
        "SELECT member_id, member_group_id, mgroup_others FROM core_members WHERE member_id IN "
        "(SELECT ignore_ignore_id FROM core_ignored_users)")}
    imported = no_effect = partial = unignorable = skipped = widened = 0
    batch = []
    for r in rows:
        owner, target = user_map.get(int(r["ignore_owner_id"])), user_map.get(int(r["ignore_ignore_id"]))
        posts, messages = bool(intval_default(r["ignore_topics"], 0)), bool(intval_default(r["ignore_messages"], 0))
        if not (posts or messages):
            if intval_default(r["ignore_signatures"], 0) or intval_default(r["ignore_mentions"], 0):
                partial += 1
            else:
                no_effect += 1
            continue
        member = members.get(int(r["ignore_ignore_id"]))
        if member is None or not owner or not target or owner == target:
            skipped += 1
            continue
        if not ips_member_can_be_ignored(member, groups, mod_perms):
            unignorable += 1
            continue
        if posts != messages:
            widened += 1
        batch.append((owner, target))
    for owner, target in batch:
        dst.execute("INSERT IGNORE INTO ignored_user (user_id, ignored_user_id, ignored_at) VALUES (%s, %s, NULL)",
                    (owner, target))
        imported += 1
    checkpoint(dst, state)
    if widened:
        state.diagnostic(phase, "info", "ips_ignore_widened",
                          f"{widened} IPS ignore(s) covered only posts or only messages; in Flarum each now "
                          f"collapses the member's posts and refuses new PMs from them.", context={"rows": widened})
    if partial:
        state.diagnostic(phase, "info", "ips_ignore_signatures_mentions_only",
                          f"{partial} IPS ignore(s) covered only signatures or mentions, which fof/ignore-users "
                          f"can't do on their own; not imported.", context={"rows": partial})
    if unignorable:
        state.diagnostic(phase, "info", "ips_ignore_target_unignorable",
                          f"{unignorable} IPS ignore(s) named a member IPS doesn't let be ignored (their group, "
                          f"or a moderator without 'can be ignored'), so IPS wasn't honouring them; not imported.",
                          context={"rows": unignorable})
    state.mark_phase_done(phase)
    log(f"[{phase}] done: {imported} imported, {partial} signatures/mentions only, {no_effect} with nothing "
        f"ignored, {unignorable} of members who can't be ignored, {skipped} skipped")


# ───────────────────────────── optional phase: signatures ──────────────────

# core_groups.g_bitoptions bit: g_sig_unit counts days since joining, not posts (IPS\\Member\\Group).
IPS_GBW_SIG_UNIT_DAYS = 8


def ips_member_signature_shown(member: dict, groups: dict[int, dict], now: Optional[int] = None) -> bool:
    """Member::canEditSignature() for one member, with signatures switched on site-wide. IPS
    merges a member's groups (GroupLimits): signatures are allowed when any of them allows them,
    and the post-count or days-since-joining threshold (g_sig_unit) is the smallest, with 0 (none)
    winning; whether it counts days comes from the primary group's g_bitoptions."""
    ids = [intval_default(member.get("member_group_id"), 0)]
    ids += [intval_default(g, 0) for g in str(member.get("mgroup_others") or "").split(",") if g.strip()]
    mine = [groups[g] for g in ids if g in groups]
    if not any(ips_group_allows_signatures(g) for g in mine):
        return False
    unit = min(intval_default(g.get("g_sig_unit"), 0) for g in mine)
    if unit <= 0:
        return True
    primary = groups.get(ids[0], {})
    if intval_default(primary.get("g_bitoptions"), 0) & IPS_GBW_SIG_UNIT_DAYS:
        joined = intval_default(member.get("joined"), 0)
        return ((now if now is not None else int(time.time())) - joined) // 86400 >= unit
    return intval_default(member.get("member_posts"), 0) >= unit


def migrate_signatures(src: MySQLConn, dst: MySQLConn, state: StateStore,
                        user_map: dict[int, int], content_mode: str, mode: str) -> None:
    """Every stored IPS signature -> users.signature (fof/signature), whether or not IPS showed
    it. fof/signature shows any stored signature under its author's posts, whatever their
    permissions, so mode 'stored' (--with-signatures=stored) takes the extension out of Flarum's
    enabled list: the signatures wait in users.signature until an admin enables it. Mode
    'enabled' (plain --with-signatures) makes sure it is enabled. Who may write one
    (haveSignature) is decided in migrate_permissions(): IPS's switches, or Members when IPS has
    signatures off site-wide and mode is 'enabled'."""
    phase = "signatures"
    if not dst.column_exists("users", "signature"):
        warn("Skipping signatures: fof-signature's users.signature column is not present on the target.")
        return
    keep_disabled = mode == "stored"
    if dst.table_exists("settings") and dst_set_extension_enabled(dst, "fof-signature", not keep_disabled):
        require_followup(
            "php flarum cache:clear",
            "fof/signature was " + ("disabled" if keep_disabled else "enabled") + " in Flarum's extension "
            "list (--with-signatures" + ("=stored" if keep_disabled else "") + "); the forum's JavaScript "
            "follows only once the cache is cleared.",
        )
    if state.phase_is_done(phase):
        return
    sigs_on = ips_signatures_enabled(src)
    groups = {int(g["g_id"]): g for g in src.fetchall("SELECT * FROM core_groups")}
    conn = src.new_streaming_cursor()
    imported = skipped = not_shown = 0
    try:
        with conn.cursor() as cur:
            cur.execute(
                "SELECT member_id, signature, member_group_id, mgroup_others, member_posts, joined "
                "FROM core_members WHERE member_id > 0 "
                "AND TRIM(COALESCE(signature,'')) <> '' ORDER BY member_id"
            )
            for row in cur:
                source_id = int(row["member_id"])
                user_id = user_map.get(source_id)
                if not user_id:
                    skipped += 1
                    continue
                if not (sigs_on and ips_member_signature_shown(row, groups)):
                    not_shown += 1
                if state.get_map("signature", source_id) is not None:
                    imported += 1
                    continue
                content, degraded = safe_clean_and_render(row.get("signature"), content_mode)
                if "IPSUSERMENTIONTOKEN" in content:
                    # Not a post, so no mentions table to back a USERMENTION: plain "@Name".
                    content, _mentioned = substitute_user_mention_tokens(content, None)
                if degraded:
                    state.diagnostic(phase, "warning", "ips_signature_render_recursion_limit",
                                      "Signature HTML nested too deeply to render fully; stored as "
                                      "flattened plain text instead.", "user", source_id)
                dst.update("users", {"signature": content}, "id=%s", (user_id,))
                state.put_map("signature", source_id, 1)
                imported += 1
                if imported % 1000 == 0:
                    checkpoint(dst, state)
    finally:
        conn.close()
    checkpoint(dst, state)
    if keep_disabled and imported:
        state.diagnostic(phase, "info", "signatures_stored_extension_disabled",
                          f"{imported} signature(s) imported and fof/signature disabled; they appear once "
                          f"it is enabled again.", context={"signatures": imported})
    elif not_shown:
        why = ("signatures are switched off site-wide in IPS" if not sigs_on
               else "their groups don't allow signatures, or they hadn't reached the group's post or day threshold")
        state.diagnostic(phase, "warning", "ips_signatures_not_shown",
                          f"{not_shown} imported signature(s) weren't shown in IPS ({why}); Flarum shows them.",
                          context={"signatures": not_shown})
    state.mark_phase_done(phase)
    log(f"[{phase}] done: {imported} imported ({not_shown} of them not shown in IPS), {skipped} skipped"
        + ("; fof/signature left disabled" if keep_disabled else ""))


# ───────────────────────────── optional phase: private messages ────────────

def migrate_private_messages(src: MySQLConn, dst: MySQLConn, state: StateStore, args: argparse.Namespace,
                              user_map: dict[int, int], post_map: dict[int, int],
                              uploads_root_real: Optional[str], run_tag: str, content_mode: str) -> None:
    """IPS conversations -> fof/byobu private discussions.

    Deliberately NOT modeled on the PHP reference tool's --private-messages
    mode, which depends on fof-byobu being enabled inside a *live* Flarum
    app and a previously-completed base run -- out of reach for a standalone
    script. Instead: checked fof/byobu's own real source directly
    (FriendsOfFlarum/byobu, tag 1.4.7 -- the latest release compatible with
    `flarum/core: ^1.8.6`) and found a private conversation needs nothing
    Byobu-specific at all beyond one extra pivot table: it's a completely
    ordinary `discussions` row (`is_private=1`) with completely ordinary
    `posts` rows, visible only to whoever has a `recipients` row pointing at
    it (`removed_at IS NULL`) -- confirmed by reading
    Access/RecipientsConstraint.php's actual visibility-scoping query
    directly, not assumed. That means this reuses `dst_finalize_discussion()`
    and the whole attachment-copy/registration pipeline unchanged; the only
    genuinely new piece is populating `recipients` itself.
    """
    phase = "private-messages"
    for table in ("discussions", "posts", "recipients"):
        if not dst.table_exists(table):
            warn("Skipping private messages: fof-byobu's `recipients` table is not present on the target.")
            return
    if not src.table_exists("core_message_topics"):
        warn("Skipping private messages: source has no core_message_topics table.")
        return
    if state.phase_is_done(phase):
        return

    has_discussion_user = dst.table_exists("discussion_user")
    upsert_read_sql = ("INSERT INTO `discussion_user` (user_id, discussion_id, last_read_post_number, last_read_at) "
                        "VALUES (%s, %s, %s, %s) ON DUPLICATE KEY UPDATE "
                        "last_read_post_number=VALUES(last_read_post_number), last_read_at=VALUES(last_read_at)")

    topics = src.fetchall(PM_TOPICS_QUERY)
    log(f"[{phase}] {len(topics)} source conversations")

    messages_by_topic: dict[int, list[dict]] = {}
    for m in src.fetchall(PM_MESSAGES_QUERY):
        messages_by_topic.setdefault(int(m["msg_topic_id"]), []).append(m)

    participants_by_topic: dict[int, list[dict]] = {}
    for p in src.fetchall(PM_PARTICIPANTS_QUERY):
        participants_by_topic.setdefault(int(p["map_topic_id"]), []).append(p)

    # Attachments: exactly migrate_attachments()'s own copy/registration
    # pipeline, just scoped to location_key='core_Messaging'. attach_id is
    # unique across the whole IPS install regardless of surface, so sharing
    # the same state.get_asset("attachment", ...) idempotency key with the
    # forum-attachments phase is correct, not a collision risk.
    can_copy_attachments = (not args.skip_attachments and uploads_root_real is not None
                             and dst.table_exists("fof_upload_files") and dst.table_exists("fof_upload_file_posts"))
    pm_attachments_by_message: dict[int, dict[int, dict]] = {}
    pm_previews: dict[int, dict] = {}
    if can_copy_attachments:
        pm_unique: dict[int, dict] = {}
        for r in src.fetchall(PM_ATTACHMENTS_QUERY):
            pm_attachments_by_message.setdefault(int(r["mapped_post_id"]), {})[int(r["attach_id"])] = r
            pm_unique[int(r["attach_id"])] = r
        if pm_unique:
            files_root = os.path.join(args.public_path, "assets", "files")
            max_bytes = args.max_attachment_mb * 1024 * 1024
            copied = failed = 0
            for attach_id, row in pm_unique.items():
                try:
                    asset = copy_attachment_file(state, run_tag, uploads_root_real, files_root, row, max_bytes)
                except (IpsAssetUnavailable, OSError, RuntimeError) as e:
                    state.diagnostic(phase, "warning", "ips_pm_attachment_copy_failed", str(e),
                                      "attachment", attach_id)
                    failed += 1
                    continue
                actor_source = intval_default(row.get("attach_member_id"), 0)
                actor_target = user_map.get(actor_source) if actor_source else None
                file_row = insert_fof_upload_file(dst, state, row, asset, actor_target, args.base_url or "", hidden=False)
                pm_previews[attach_id] = file_row
                copied += 1
            checkpoint(dst, state)
            log(f"[{phase}] {copied} PM attachments copied, {failed} failed")

    # No live database yet has any of this run's target ids for a forum post
    # a PM might quote (that phase already finished, but its own in-memory
    # post_target_info cache is scoped to migrate_posts() and not visible
    # here) -- substitute_quote_tokens() falls back to a direct lookup on a
    # cache miss, which is exactly the case for every quote here. Fine at
    # this volume: a small fraction of a small phase.
    pm_post_target_info: dict[int, tuple[int, int]] = {}
    has_post_mentions_user = dst.table_exists("post_mentions_user")
    has_user_mentions_created_at = has_post_mentions_user and dst.column_exists("post_mentions_user", "created_at")

    unmapped_author_names: dict[int, str] = {}
    imported = skipped_topics = removed_recipients = 0
    for topic in topics:
        source_topic_id = int(topic["mt_id"])
        if state.get_map("pm-topic", source_topic_id) is not None:
            imported += 1
            continue

        participants = participants_by_topic.get(source_topic_id, [])
        target_participants: dict[int, dict] = {}
        for p in participants:
            source_user_id = int(p["map_user_id"])
            target_uid = user_map.get(source_user_id)
            if not target_uid:
                continue
            target_participants[source_user_id] = {
                "target_id": target_uid,
                "active": intval_default(p.get("map_user_active"), 1) == 1,
                "left_time": intval_default(p.get("map_left_time"), 0),
                "read_time": intval_default(p.get("map_read_time"), 0),
                "has_unread": intval_default(p.get("map_has_unread"), 0) == 1,
            }
        if not any(info["active"] for info in target_participants.values()):
            # IPS deletes a conversation once nobody active is left in it (rebuildParticipants()),
            # so this only happens when the active members weren't migrated.
            state.diagnostic(phase, "info", "ips_pm_no_active_participants",
                              "Excluded IPS conversation with no mappable participant still in it.",
                              "pm-topic", source_topic_id)
            skipped_topics += 1
            continue
        if len(target_participants) < 2:
            # A private conversation needs at least two mappable participants
            # to mean anything. IPS lets the last person leave and the
            # conversation linger with just its creator, and a participant's
            # account might have been deliberately excluded via
            # --user-mappings -- either way, not worth creating an empty
            # PM shell for.
            state.diagnostic(phase, "info", "ips_pm_too_few_participants",
                              "Excluded IPS conversation with fewer than two mappable participants.",
                              "pm-topic", source_topic_id)
            skipped_topics += 1
            continue

        topic_messages = sorted(messages_by_topic.get(source_topic_id, []), key=lambda m: int(m["msg_id"]))
        if not topic_messages:
            skipped_topics += 1
            continue

        starter_source_id = int(topic["mt_starter_id"])
        starter_target_id = user_map.get(starter_source_id)
        created_at = to_datetime(topic.get("mt_start_time"))
        # IPS 3 stored conversation titles HTML-encoded (`Finally&#33;`), and IPS 4 shows them
        # decoded (its templates escape without double-encoding), so decode once.
        title = html_unescape(topic.get("mt_title") or "").strip() or "Conversation"

        discussion_id = dst.insert("discussions", {
            "title": limit(title, 200), "slug": slugify(title) or "conversation",
            "comment_count": 0, "participant_count": 0,
            "created_at": created_at, "user_id": starter_target_id,
            "last_posted_at": created_at, "last_posted_user_id": starter_target_id,
            "is_private": 1,
        })

        number = 0
        for msg in topic_messages:
            source_msg_id = int(msg["msg_id"])
            author_source = intval_default(msg.get("msg_author_id"), 0)
            author_target = user_map.get(author_source) if author_source else None
            pm_prefix_author = None
            if author_source and author_target is None:
                state.diagnostic(phase, "warning", "ips_pm_author_unmapped",
                                  "Imported IPS private message without its unmapped source author.",
                                  "pm-message", source_msg_id)
                # core_message_posts stores no author name, so take it from the member row
                # (gone if the member was deleted, and then there's no name to give).
                if author_source not in unmapped_author_names:
                    row = src.fetchone("SELECT name FROM core_members WHERE member_id = %s", (author_source,))
                    unmapped_author_names[author_source] = strip_tags((row or {}).get("name") or "").strip()
                pm_prefix_author = unmapped_author_names[author_source] or None
            msg_attachments = pm_attachments_by_message.get(source_msg_id, {})
            raw_html, inline_used = rewrite_attachment_placeholders(str(msg.get("msg_post") or ""), msg_attachments)
            content, degraded = safe_clean_and_render(raw_html, content_mode, prefix_author=pm_prefix_author)
            if degraded:
                state.diagnostic(phase, "warning", "ips_pm_render_recursion_limit",
                                  "Private message HTML nested too deeply to render fully; stored as "
                                  "flattened plain text instead.", "pm-message", source_msg_id)
            msg_previews = {aid: functools.partial(attachment_markup, pm_previews[aid], content_mode)
                            for aid in msg_attachments if aid in pm_previews}
            if msg_previews:
                content = substitute_attachment_tokens(content, msg_previews, inline_used)
            if "IPSQUOTEREFTOKEN" in content:
                content, _mentioned = substitute_quote_tokens(content, post_map, pm_post_target_info, dst, content_mode)
            mentioned_users: list[int] = []
            if "IPSUSERMENTIONTOKEN" in content:
                content, mentioned_users = substitute_user_mention_tokens(content, user_map)

            number += 1
            post_id = dst.insert("posts", {
                "discussion_id": discussion_id, "number": number,
                "created_at": to_datetime(msg.get("msg_date")), "user_id": author_target,
                # NOT 1: core's ScopePostVisibility hides *any* post with
                # is_private=true unless something grants a Post-level
                # `viewPrivate` ability -- fof/byobu only registers that for
                # the Discussion model (see its extend.php), never Post.
                # Privacy here is enforced entirely at the discussion level
                # (recipients + discussions.is_private); flagging the posts
                # too invokes this unrelated, ungranted core mechanism and
                # hides every migrated PM message from everyone, including
                # its own recipients -- confirmed against a real installed
                # instance: the discussion itself showed correctly (title,
                # recipients, comment_count badge) but its PostStream loaded
                # "0 of 0 posts".
                "type": "comment", "content": content, "is_private": 0,
            })
            for aid in msg_attachments:
                if aid in pm_previews:
                    attach_file_to_post(dst, pm_previews[aid]["id"], post_id)
            if has_post_mentions_user:
                for user_id in mentioned_users:
                    pivot_row = {"post_id": post_id, "mentions_user_id": user_id}
                    if has_user_mentions_created_at:
                        pivot_row["created_at"] = utc_now()
                    dst.insert_ignore("post_mentions_user", pivot_row)

        post_times = [to_datetime(m.get("msg_date")) for m in topic_messages]
        for info in target_participants.values():
            # Someone who left or was removed stays a recipient, as byobu records it, but with
            # removed_at set, so they lose access as in IPS. IPS only records when they left if
            # they did it by emptying a folder; otherwise the last time they read it is the
            # closest bound (they can't read it after leaving), else the conversation's start.
            if info["active"]:
                removed_at = None
            elif info["left_time"] > 0:
                removed_at = to_datetime(info["left_time"])
            elif info["read_time"] > 0:
                removed_at = to_datetime(info["read_time"])
            else:
                removed_at = created_at
            removed_recipients += removed_at is not None
            dst.insert_ignore("recipients", {
                "discussion_id": discussion_id, "user_id": info["target_id"], "group_id": None,
                "created_at": created_at, "updated_at": created_at, "removed_at": removed_at,
            })
            # Port of the PHP reference tool's IpsPrivateMessageState::
            # lastReadPostNumber(): IPS's own map_has_unread flag is the
            # authoritative signal (not just a raw map_read_time-vs-post-time
            # comparison) -- if it says "read", trust that even if read_time
            # is 0/missing; if it says "unread" but every post's timestamp
            # looks <= read_time (a stale/inconsistent read_time), fall back
            # to marking the second-to-last post read rather than losing the
            # "there IS something unread" signal entirely.
            if has_discussion_user:
                if not info["has_unread"]:
                    last_read_number = number
                elif info["read_time"] <= 0:
                    last_read_number = 0
                else:
                    read_dt = to_datetime(info["read_time"])
                    last_read_number = next(
                        (max(0, i - 1) for i, t in enumerate(post_times, start=1) if t > read_dt),
                        max(0, number - 1),
                    )
                last_read_at = to_datetime(info["read_time"]) if info["read_time"] > 0 else None
                dst.execute(upsert_read_sql, (info["target_id"], discussion_id, last_read_number, last_read_at))

        dst_finalize_discussion(dst, discussion_id)
        state.put_map("pm-topic", source_topic_id, discussion_id)
        imported += 1
        if imported % 200 == 0:
            checkpoint(dst, state)
            log(f"[{phase}] {imported}/{len(topics)} conversations...")

    checkpoint(dst, state)
    state.mark_phase_done(phase)
    log(f"[{phase}] done: {imported} imported, {skipped_topics} conversations skipped, "
        f"{removed_recipients} participants who had left or been removed kept as removed recipients "
        f"(this run)")


# ───────────────────────────── phase: internal links ───────────────────────

def _unwrap_internal_link(body: str, token: str) -> str:
    """Drop the <URL> around an unresolvable token, keeping its visible text (and the
    rich-editable `[`/`](…)` markers with it)."""
    t = re.escape(token)
    body = re.sub(rf'<URL url="{t}">(?:<s>\[</s>)?(.*?)(?:<e>\]\({t}\)</e>)?</URL>', r"\1", body, flags=re.S)
    return body.replace(token, "")


def resolve_internal_links(src: MySQLConn, dst: MySQLConn, state: StateStore, topic_map: dict[int, int],
                           post_map: dict[int, int], tag_map: dict[int, int], user_map: dict[int, int],
                           base_url: str) -> None:
    """Resolves internal_link_placeholder() tokens left by the cleaner in posts, PMs and
    signatures, once everything they can point at has been migrated: a topic/post link becomes
    /d/<discussion>[/<number>], a forum link /t/<slug>, a profile link /u/<username>, an
    attachment.php link the fof/upload file URL. Built from --base-url (relative if it's not
    given). A target that wasn't migrated (hidden content without --with-hidden-content, a
    deleted topic, another site's id) loses the link and keeps its text."""
    phase = "internal-links"
    if state.phase_is_done(phase):
        return
    base = (base_url or "").rstrip("/")
    has_uploads = dst.table_exists("fof_upload_files")
    cache: dict[str, Optional[str]] = {}

    def resolve(kind: str, ref: str, sub_id: int) -> Optional[str]:
        if kind == "attachfile":
            try:
                path = base64.urlsafe_b64decode(ref + "=" * (-len(ref) % 4)).decode("utf-8")
            except Exception:
                return None
            row = src.fetchone("SELECT attach_id FROM core_attachments WHERE attach_location=%s "
                               "OR attach_thumb_location=%s ORDER BY attach_id LIMIT 1", (path, path))
            if not row:
                return None
            kind, ref = "attachment", str(row["attach_id"])
        if kind == "tag":
            try:
                name = base64.urlsafe_b64decode(ref + "=" * (-len(ref) % 4)).decode("utf-8")
            except Exception:
                return None
            row = dst.fetchone("SELECT slug FROM tags WHERE name=%s ORDER BY id LIMIT 1", (name,))
            return f"{base}/t/{urllib_quote(row['slug'])}" if row else None
        source_id = int(ref)
        if kind == "topic":
            target_post = post_map.get(sub_id) if sub_id else None
            row = dst.fetchone("SELECT discussion_id, number FROM posts WHERE id=%s",
                               (target_post,)) if target_post else None
            if row:
                return f"{base}/d/{row['discussion_id']}/{row['number']}"
            discussion = topic_map.get(source_id)
            return f"{base}/d/{discussion}" if discussion else None
        if kind == "forum":
            tag = tag_map.get(source_id)
            row = dst.fetchone("SELECT slug FROM tags WHERE id=%s", (tag,)) if tag else None
            return f"{base}/t/{urllib_quote(row['slug'])}" if row else None
        if kind == "profile":
            user = user_map.get(source_id)
            row = dst.fetchone("SELECT username FROM users WHERE id=%s", (user,)) if user else None
            return f"{base}/u/{urllib_quote(row['username'])}" if row else None
        # Forum and PM attachments share this asset key (see insert_fof_upload_file()).
        asset = state.get_asset("attachment", source_id)
        row = (dst.fetchone("SELECT url FROM fof_upload_files WHERE id=%s", (asset["target_id"],))
               if asset is not None and asset["state"] == "linked" and asset["target_id"]
               and has_uploads else None)
        return str(row["url"]) if row and row.get("url") else None

    targets = [("posts", "content")]
    if dst.column_exists("users", "signature"):
        targets.append(("users", "signature"))
    resolved = unresolved = 0
    for table, column in targets:
        last_id = 0
        while True:
            rows = dst.fetchall(f"SELECT id, `{column}` AS body FROM `{table}` WHERE id > %s "
                                f"AND `{column}` LIKE %s ORDER BY id LIMIT 500", (last_id, "%IPSLINKTOKEN%"))
            if not rows:
                break
            for row in rows:
                last_id = int(row["id"])
                content = str(row["body"])
                root_match = _ROOT_TAG_RE.match(content)
                body = root_match.group(2) if root_match else content
                for token in dict.fromkeys(m.group(0) for m in _INTERNAL_LINK_TOKEN_RE.finditer(body)):
                    if token not in cache:
                        kind, ref, sub_id = _INTERNAL_LINK_TOKEN_RE.fullmatch(token).groups()
                        cache[token] = resolve(kind, ref, int(sub_id))
                    url = cache[token]
                    if url:
                        body = body.replace(f'url="{token}"', f'url="{html_escape(url, quote=True)}"')
                        body = body.replace(token, _esc(url))
                        resolved += 1
                    else:
                        body = _unwrap_internal_link(body, token)
                        unresolved += 1
                        kind, ref, sub_id = _INTERNAL_LINK_TOKEN_RE.fullmatch(token).groups()
                        state.diagnostic(phase, "info", "ips_internal_link_unresolved",
                                         "Link to a page of the old forum whose target wasn't migrated; "
                                         "kept its text without the link.", table, last_id,
                                         context={"kind": kind, "source_id": ref,
                                                  "comment": int(sub_id) or None})
                dst.execute(f"UPDATE `{table}` SET `{column}`=%s WHERE id=%s",
                            (_wrap_content(body) if root_match else body, last_id))
            checkpoint(dst, state)
    checkpoint(dst, state)
    state.mark_phase_done(phase)
    log(f"[{phase}] done: {resolved} links resolved, {unresolved} unresolvable kept as text")


# ───────────────────────────── optional phase: linked uploads ──────────────

def migrate_linked_uploads(src: MySQLConn, dst: MySQLConn, state: StateStore, public_path: Optional[str],
                           uploads_root_real: Optional[str], run_tag: str, base_url: str,
                           max_bytes: int) -> None:
    """Images members embedded by their address in the old forum's uploads/ folder
    (`https://old.example/uploads/monthly_2019_05/photo.jpg`, mostly IPS 3's lazy-loaded
    `data-src` images and pictures pasted from other posts), rather than as attachments of the
    post. The posts phase keeps those addresses as they are, so they break once the old forum
    leaves its address. Each file is copied into Flarum's assets/files/ and the address rewritten
    in posts, PMs and signatures. A file that is also an attachment the attachments phase already
    copied is pointed at that copy. Only images are copied (sniff_mime(), the same safe_extension()
    refusals as attachments, the --max-attachment-mb limit), only from inside --uploads-root; any
    other address, and a file that is gone, is left as it was and reported."""
    phase = "linked-uploads"
    if state.phase_is_done(phase):
        return
    if _IPS_UPLOADS_URL_RE is None or not uploads_root_real or not public_path:
        log(f"[{phase}] skipped: needs --uploads-root, --public-path and the old forum's address "
            "(--ips-url, or --base-url)")
        return
    files_root = os.path.join(public_path, "assets", "files")
    base = (base_url or "").rstrip("/")
    cache: dict[str, Optional[str]] = {}
    counts = {"copied": 0, "reused": 0, "missing": 0, "refused": 0}

    def existing(final_rel: Optional[str]) -> bool:
        return bool(final_rel) and os.path.isfile(os.path.join(files_root, *str(final_rel).split("/")))

    def resolve(encoded: str, table: str, row_id: int) -> Optional[str]:
        rel = urllib_unquote(encoded)
        att = src.fetchone("SELECT attach_id FROM core_attachments WHERE attach_location=%s "
                           "ORDER BY attach_id LIMIT 1", (rel,))
        if att:
            asset = state.get_asset("attachment", att["attach_id"])
            if asset is not None and existing(asset["final_path"]):
                counts["reused"] += 1
                return str(asset["final_path"])
        asset = state.get_asset("linked-upload", rel)
        if asset is not None and asset["state"] == "finalized" and existing(asset["final_path"]):
            counts["copied"] += 1
            return str(asset["final_path"])
        try:
            source = source_asset_path(uploads_root_real, rel)
            size = os.path.getsize(source)
            if size > max_bytes:
                raise IpsAssetUnavailable(f"over the {human_size(max_bytes)} limit")
            mime = sniff_mime(source, rel)
            if not mime.startswith("image/"):
                raise IpsAssetUnavailable(f"not an image ({mime})")
            ext = safe_extension(mime, rel)
        except IpsAssetUnavailable as e:
            gone = "missing" in str(e)
            counts["missing" if gone else "refused"] += 1
            state.diagnostic(phase, "warning", "ips_linked_upload_missing" if gone else "ips_linked_upload_refused",
                             f"An image linked from the old forum's uploads/ folder ({rel}) "
                             + ("isn't in --uploads-root" if gone else f"wasn't copied: {e}")
                             + "; its old address was kept.", table, row_id, context={"path": rel})
            return None
        token = hashlib.sha256(f"{run_tag}\0linked-upload\0{rel}".encode()).hexdigest()
        final_rel = f"importer/{run_tag}/{token[:2]}/{token}.{ext}"
        target = os.path.join(files_root, *final_rel.split("/"))
        os.makedirs(os.path.dirname(target), exist_ok=True)
        tmp = target + ".part"
        hasher = hashlib.sha256()
        with open(source, "rb") as fin, open(tmp, "wb") as fout:
            while True:
                chunk = fin.read(1024 * 1024)
                if not chunk:
                    break
                hasher.update(chunk)
                fout.write(chunk)
        if os.path.getsize(tmp) != size:
            os.unlink(tmp)
            raise RuntimeError(f"Copied linked upload {rel} failed size verification.")
        os.replace(tmp, target)
        state.put_asset("linked-upload", rel, final_path=final_rel, expected_size=size,
                        expected_sha256=hasher.hexdigest(), state="finalized")
        counts["copied"] += 1
        return final_rel

    targets = [("posts", "content")]
    if dst.column_exists("users", "signature"):
        targets.append(("users", "signature"))
    rewritten_rows = rewritten_links = 0
    for table, column in targets:
        last_id = 0
        while True:
            rows = dst.fetchall(f"SELECT id, `{column}` AS body FROM `{table}` WHERE id > %s "
                                f"AND `{column}` LIKE %s ORDER BY id LIMIT 500", (last_id, "%/uploads/%"))
            if not rows:
                break
            for row in rows:
                last_id = int(row["id"])
                body = str(row["body"])
                hits = 0

                def swap(m: re.Match) -> str:
                    nonlocal hits
                    path = html_unescape(m.group(1))
                    if path not in cache:
                        cache[path] = resolve(path, table, last_id)
                    if cache[path] is None:
                        return m.group(0)
                    hits += 1
                    return html_escape(f"{base}/assets/files/{cache[path]}", quote=True)

                new_body = _IPS_UPLOADS_URL_RE.sub(swap, body)
                if hits:
                    dst.execute(f"UPDATE `{table}` SET `{column}`=%s WHERE id=%s", (new_body, last_id))
                    rewritten_rows += 1
                    rewritten_links += hits
            checkpoint(dst, state)
    checkpoint(dst, state)
    state.mark_phase_done(phase)
    log(f"[{phase}] done: {rewritten_links} addresses rewritten in {rewritten_rows} posts/signatures; "
        f"files: {counts['copied']} copied, {counts['reused']} already copied as attachments, "
        f"{counts['missing']} missing, {counts['refused']} refused")


# ───────────────────────────── optional phase: read state ──────────────────

def migrate_read_state(src: MySQLConn, dst: MySQLConn, state: StateStore,
                        user_map: dict[int, int], topic_map: dict[int, int]) -> None:
    """Port of IPS's per-user forum read/unread tracking onto Flarum's
    `discussion_user` (last_read_post_number/last_read_at) -- not attempted
    by the PHP reference importer at all, since IPS's scheme has no direct
    table to copy 1:1; this reimplements its actual semantics instead.

    Source: `core_item_markers` (item_app='forums'), one row per
    (member, forum) actually visited: `item_global_reset` is a "mark all read
    as of this timestamp" baseline for that whole forum, and `item_read_array`
    is a JSON {topic_id: timestamp} map of more specific per-topic visits
    layered on top of it. `last_read_post_number` is computed against this
    run's own migrated `posts` (not `discussions.comment_count`, which isn't
    necessarily finalized yet if this runs before finalize_counts()).

    **`core_members.marked_site_read` is a second, separate reset baseline --
    site-wide, not per-forum -- and this was previously missing entirely.**
    User-reported: "many topics now showing as unread" in Flarum against
    "only 1 or 2 unreads" on the live IP.Board site. Investigated against the
    real IPS 4.7 application source (a full site backup includes it, not
    just the DB dump -- `system/Content/Item.php::unreadFromData()` and
    `system/Member/Member.php::markAllAsRead()`/`markersResetTimes()`), not
    re-derived from the schema. Two things confirmed directly from that
    source, neither obvious from the schema alone:

    - `Member::markAllAsRead()` -- IPS's "mark entire site read" action --
      does `DELETE FROM core_item_markers WHERE item_member_id=?` and sets
      `core_members.marked_site_read = time()`. **Nothing else.** A member
      who uses this (a realistic, ordinary thing for an active member or
      admin to do) can have few or *zero* `core_item_markers` rows at all,
      with their entire read history living only in that one column.
    - `Item::unreadFromData()` -- the actual per-topic read/unread decision
      -- computes its baseline as `resetTime = max(that forum's own
      item_global_reset, marked_site_read)`, checked *even when no
      `core_item_markers` row exists for that forum at all*. This script
      used to read only `core_item_markers`, so any forum a member hadn't
      individually re-visited *since their last site-wide reset* got no
      baseline whatsoever -- every topic in it defaulted to unread in
      Flarum, regardless of the real site-wide reset covering it on IPS.

    Quantified against the real dataset before fixing this: the site's own
    admin account had a `marked_site_read` of 2026-08-26 (11 days before the
    backup) but only 7 `core_item_markers` rows -- one per forum specifically
    re-visited since then, out of 19 forums total. **1,053 of that member's
    2,100 topics** (every topic in the other 12 forums, all with their last
    activity before that reset) had no marker of any kind and would have
    imported as unread, though every one of them reads as read on IP.Board
    via the site-wide reset alone. Fixed by computing an effective
    (member, forum) reset as `max(the forum's own marker reset if one
    exists, that member's marked_site_read)` for *every* forum a migrated
    topic lives in, not only forums that happen to have their own marker
    row -- mirroring `unreadFromData()`'s formula exactly. Gated on
    `core_members.marked_site_read` actually existing, for an older IPS
    version that might lack it.

    The forum-specific `item_global_reset`, on the other hand, only ever
    covers a topic that already existed by that time; this remains gated on
    `created_at <= reset` below, matching a real "mark all read" behaving
    the same way for anything posted afterward -- though this turns out to
    be mathematically redundant with the later last-post-number comparison
    (a topic can never have activity before its own creation), kept for
    clarity rather than because it changes any outcome."""
    phase = "read-state"
    if not dst.table_exists("discussion_user"):
        warn("Skipping read-state import: target has no `discussion_user` table.")
        return
    if not src.table_exists("core_item_markers"):
        warn("Skipping read-state import: source has no `core_item_markers` table.")
        return
    if state.phase_is_done(phase):
        return

    tids = list(topic_map.keys())
    forum_topics: dict[int, list[int]] = {}
    if tids:
        placeholders = ",".join(["%s"] * len(tids))
        for r in src.fetchall(f"SELECT tid, forum_id FROM forums_topics WHERE tid IN ({placeholders})", tuple(tids)):
            forum_topics.setdefault(int(r["forum_id"]), []).append(int(r["tid"]))

    disc_ids = list(set(topic_map.values()))
    post_stats: dict[int, tuple[int, datetime]] = {}
    disc_created: dict[int, datetime] = {}
    if disc_ids:
        placeholders = ",".join(["%s"] * len(disc_ids))
        for r in dst.fetchall(
            f"SELECT discussion_id, MAX(number) m, MAX(created_at) last_at FROM posts "
            f"WHERE type='comment' AND discussion_id IN ({placeholders}) GROUP BY discussion_id",
            tuple(disc_ids),
        ):
            post_stats[int(r["discussion_id"])] = (int(r["m"]), r["last_at"])
        for r in dst.fetchall(f"SELECT id, created_at FROM discussions WHERE id IN ({placeholders})", tuple(disc_ids)):
            disc_created[int(r["id"])] = r["created_at"]

    # Per-(member, forum) marker rows -- the specific, individually-visited
    # baseline. Keyed for merging against the site-wide fallback below.
    markers_by_key: dict[tuple[int, int], dict] = {}
    for marker in src.fetchall(
        "SELECT item_member_id, item_app_key_1, item_global_reset, item_read_array "
        "FROM core_item_markers WHERE item_app='forums'"
    ):
        member_id = intval_default(marker.get("item_member_id"), 0)
        forum_id = intval_default(marker.get("item_app_key_1"), 0)
        if not member_id:
            continue
        read_array = decode_structured(marker.get("item_read_array"))
        markers_by_key[(member_id, forum_id)] = {
            "global_reset": intval_default(marker.get("item_global_reset"), 0),
            "read_array": read_array if isinstance(read_array, dict) else {},
        }

    # The site-wide "mark all read" baseline -- see the docstring above for
    # why this has to be merged in per-forum rather than trusted alone: it's
    # the *only* thing covering a forum the member never individually
    # re-visited after using it.
    site_reset_by_member: dict[int, int] = {}
    if src.column_exists("core_members", "marked_site_read") and user_map:
        placeholders = ",".join(["%s"] * len(user_map))
        for r in src.fetchall(
            f"SELECT member_id, marked_site_read FROM core_members WHERE member_id IN ({placeholders})",
            tuple(user_map.keys()),
        ):
            reset = intval_default(r.get("marked_site_read"), 0)
            if reset > 0:
                site_reset_by_member[int(r["member_id"])] = reset

    member_ids = {m for m, _ in markers_by_key} | set(site_reset_by_member)

    sql = ("INSERT INTO `discussion_user` (user_id, discussion_id, last_read_post_number, last_read_at) "
           "VALUES (%s, %s, %s, %s) ON DUPLICATE KEY UPDATE "
           "last_read_post_number=VALUES(last_read_post_number), last_read_at=VALUES(last_read_at)")
    batch: list[tuple] = []
    imported = skipped = via_site_reset = 0

    def flush_batch():
        nonlocal batch
        if batch:
            dst.executemany(sql, batch)
            batch = []

    for member_id in member_ids:
        user_id = user_map.get(member_id)
        if not user_id:
            continue
        site_reset = site_reset_by_member.get(member_id, 0)

        for forum_id, tids_in_forum in forum_topics.items():
            existing = markers_by_key.get((member_id, forum_id))
            forum_reset = existing["global_reset"] if existing else 0
            read_array = existing["read_array"] if existing else {}
            global_reset = max(forum_reset, site_reset)
            if global_reset <= 0 and not read_array:
                continue
            global_reset_dt = to_datetime(global_reset) if global_reset > 0 else None
            reset_is_site_only = global_reset == site_reset and site_reset > forum_reset

            for tid in tids_in_forum:
                discussion_id = topic_map.get(tid)
                stats = post_stats.get(discussion_id) if discussion_id else None
                if not stats:
                    continue
                max_number, last_post_at = stats
                created_at = disc_created.get(discussion_id)

                candidates: list[datetime] = []
                used_site_reset = False
                override = read_array.get(str(tid))
                if override is not None:
                    ov = intval_default(override, 0)
                    if ov > 0:
                        candidates.append(to_datetime(ov))
                if global_reset_dt is not None and created_at is not None and created_at <= global_reset_dt:
                    candidates.append(global_reset_dt)
                    used_site_reset = reset_is_site_only
                if not candidates:
                    continue
                effective_dt = max(candidates)

                if last_post_at is not None and effective_dt >= last_post_at:
                    last_read_number = max_number
                else:
                    last_read_number = dst.count(
                        "SELECT COUNT(*) c FROM posts WHERE discussion_id=%s AND type='comment' AND created_at<=%s",
                        (discussion_id, effective_dt),
                    )
                    if last_read_number <= 0:
                        skipped += 1
                        continue

                batch.append((user_id, discussion_id, last_read_number, effective_dt))
                imported += 1
                if used_site_reset and effective_dt == global_reset_dt:
                    via_site_reset += 1
                if len(batch) >= 500:
                    flush_batch()
                    checkpoint(dst, state)

    flush_batch()
    checkpoint(dst, state)
    state.mark_phase_done(phase)
    site_note = f" ({via_site_reset} via marked_site_read for a forum with no marker of its own)" if via_site_reset else ""
    log(f"[{phase}] done: {imported} read markers, {skipped} skipped{site_note}")


# ───────────────────────────── preflight / connection test ─────────────────

_SOURCE_REQUIRED_COLUMNS = {
    "core_groups": ["g_id", "g_view_board", "g_attach_max"],
    "core_members": ["member_id", "name", "email", "members_pass_hash", "joined", "member_group_id", "mgroup_others"],
    "core_moderators": ["id", "type", "perms"],
    "core_attachments": ["attach_id", "attach_file", "attach_location", "attach_thumb_location",
                          "attach_is_image", "attach_date", "attach_member_id", "attach_filesize", "attach_security_key"],
    "core_attachments_map": ["attachment_id", "location_key", "id1", "id2"],
    "core_permission_index": ["app", "perm_type", "perm_type_id", "perm_view", "perm_2", "perm_3", "perm_4", "perm_5"],
    "core_sys_lang_words": ["lang_id", "word_app", "word_key", "word_default", "word_custom"],
    "forums_forums": ["id", "parent_id", "position", "redirect_on", "redirect_url", "sub_can_post",
                       "min_posts_post", "min_posts_view", "can_view_others"],
    "forums_topics": ["tid", "title", "state", "starter_id", "starter_name", "start_date", "forum_id",
                       "approved", "pinned", "moved_to", "topic_firstpost"],
    "forums_posts": ["pid", "author_id", "author_name", "post_date", "post", "queued", "topic_id"],
}

_TARGET_REQUIRED_COLUMNS = {
    "groups": ["id", "name_singular", "name_plural", "color", "icon", "is_hidden"],
    "group_user": ["user_id", "group_id"],
    "users": ["id", "username", "email", "password", "joined_at", "discussion_count", "comment_count"],
    "tags": ["id", "name", "slug", "description", "color", "position", "is_restricted", "is_hidden", "discussion_count"],
    "group_permission": ["group_id", "permission"],
    "discussions": ["id", "title", "slug", "created_at", "user_id", "first_post_id", "last_post_id",
                     "last_post_number", "last_posted_at", "last_posted_user_id", "comment_count",
                     "participant_count", "is_private"],
    "discussion_tag": ["discussion_id", "tag_id"],
    "posts": ["id", "discussion_id", "number", "created_at", "user_id", "type", "content", "is_private"],
}

def selected_topics_count_query(include_hidden: bool) -> str:
    return f"""
SELECT COUNT(*) c
FROM forums_topics t
JOIN {_POSTS_SOURCE} fp ON fp.pid = t.topic_firstpost AND fp.topic_id = t.tid
JOIN forums_forums f ON f.id = t.forum_id
WHERE t.approved IN ({topic_states_sql(include_hidden)})
  AND fp.queued IN ({post_states_sql(include_hidden)})
  AND COALESCE(t.state,'') <> 'link' AND COALESCE(t.moved_to,'') = ''
  AND NOT (f.redirect_on = 1 AND COALESCE(f.redirect_url,'') <> '')
"""


def target_utc_offsets(dst: MySQLConn) -> tuple[int, int]:
    """The target session's UTC offset (seconds) in mid-January and mid-July.
    UNIX_TIMESTAMP() reads a datetime literal in the session time zone, while
    TIMESTAMPDIFF() is plain calendar arithmetic, so their difference is the
    zone's offset on that date -- no MySQL time-zone tables needed. Two dates
    six months apart catch a zone that is UTC only in winter (Europe/London)
    and southern-hemisphere DST alike."""
    row = dst.fetchone(
        "SELECT TIMESTAMPDIFF(SECOND, '1970-01-01 00:00:00', '2025-01-15 12:00:00') "
        "- UNIX_TIMESTAMP('2025-01-15 12:00:00') AS jan, "
        "TIMESTAMPDIFF(SECOND, '1970-01-01 00:00:00', '2025-07-15 12:00:00') "
        "- UNIX_TIMESTAMP('2025-07-15 12:00:00') AS jul")
    return int(row["jan"]), int(row["jul"])


def check_target_time_zone(dst: MySQLConn, allow_non_utc: bool) -> None:
    """Real Flarum declares many date columns TIMESTAMP, which MySQL converts
    from the *session* time zone to UTC on write and back on read; neither
    Flarum nor this script sets a session zone, so both get the server's
    (usually SYSTEM, i.e. the host's). The script writes UTC wall-clock
    values, so on a non-UTC server: a value in the spring-forward hour doesn't
    exist (strict error 1292 here; Flarum's non-strict session silently
    stores something else), values in the fall-back hour can shift an hour,
    and changing or moving the server's zone later shifts every TIMESTAMP but
    no DATETIME. Forcing +00:00 on this script's session alone would make its
    writes disagree with Flarum's reads, so the fix belongs on the server."""
    jan, jul = target_utc_offsets(dst)
    if jan == 0 and jul == 0:
        return
    zone = dst.fetchone("SELECT @@session.time_zone AS tz, @@system_time_zone AS sys")
    detail = (f"the target database's time zone is {zone['tz']!r} (system {zone['sys']!r}), "
              f"UTC{jan / 3600:+g}h in January and UTC{jul / 3600:+g}h in July")
    fix = ("Run the target MySQL/MariaDB in UTC -- `default-time-zone='+00:00'` under [mysqld] "
           "(or `SET GLOBAL time_zone='+00:00'` before both Flarum and this script connect), or "
           "TZ=UTC for a container -- then re-run.")
    risk = ("migrated dates in a daylight-saving changeover hour fail or are stored wrongly, and any "
            "later change of the server's zone shifts them" if jan != jul else
            "any later change of the server's zone (or a move to a host in another zone) shifts them "
            "relative to DATETIME columns")
    if allow_non_utc:
        warn(f"--allow-non-utc-target: continuing although {detail}; {risk}. {fix}")
        return
    die(f"Preflight failed: {detail}. Real Flarum stores many dates as TIMESTAMP, which MySQL "
        f"converts through that zone, so {risk}. {fix} (--allow-non-utc-target overrides this check.)")


def run_preflight(src: MySQLConn, dst: MySQLConn, with_member_moderators: bool = False) -> None:
    """Structural checks only (tables/columns exist on both sides, the fixed
    IPS/Flarum system groups are present). Unlike the PHP tool this does not
    hard-fail on unusual permission configurations (password-protected
    forums, minimum-post gating, etc.): it warns, and the permissions phase
    closes what Flarum can't express (see warn_unhandled_source_states())."""
    for table, cols in _SOURCE_REQUIRED_COLUMNS.items():
        if not src.table_exists(table):
            die(f"Preflight failed: missing source table `{table}`. Is --src-database really an "
                f"Invision Community / IP.Board 4.x+ database?")
        for c in cols:
            if not src.column_exists(table, c):
                die(f"Preflight failed: missing source column `{table}.{c}`.")

    for table, cols in _TARGET_REQUIRED_COLUMNS.items():
        if not dst.table_exists(table):
            die(f"Preflight failed: missing target table `{table}`. Is --dst-database really a Flarum "
                f"database with the Tags extension enabled?")
        for c in cols:
            if not dst.column_exists(table, c):
                die(f"Preflight failed: missing target column `{table}.{c}`.")

    for gid in _IPS_TO_FLARUM_SYSTEM_GROUPS:
        if not src.fetchone("SELECT 1 FROM core_groups WHERE g_id=%s", (gid,)):
            warn(f"Source group {gid} (normally a fixed IPS system group) is missing; it will be "
                 f"created as a regular group instead of mapped onto the matching Flarum system group.")
    for gid in (1, 2, 3):
        if not dst.fetchone("SELECT 1 FROM `groups` WHERE id=%s", (gid,)):
            die(f"Preflight failed: required target group {gid} is missing "
                f"(every fresh Flarum install has groups 1-3).")
    warn_unhandled_source_states(src, with_member_moderators)


def warn_unhandled_source_states(src: MySQLConn, with_member_moderators: bool = False) -> None:
    """Source states this script doesn't migrate faithfully, counted so a site that has them
    knows before going live. None occur on the data this script was validated against."""
    def count(sql: str, table: str, column: str) -> int:
        if not src.column_exists(table, column):
            return 0
        return src.count(sql)

    archived = count("SELECT COUNT(*) c FROM forums_topics WHERE topic_archive_status IN (1,2,4)",
                     "forums_topics", "topic_archive_status")
    if archived:
        if (ips_setting(src, "archive_remote_sql_host") or "").strip():
            warn(f"{archived} IPS topic(s) are archived, and IPS keeps its archive on a separate "
                 f"database server (archive_remote_sql_host), which this script can't read: those "
                 f"topics' archived posts will be missing. Unarchive them in IPS (ACP > Community > "
                 f"Forums > Archiving) and take a new backup first.")
        else:
            log(f"{archived} IPS topic(s) are archived; their posts are read from "
                f"forums_archive_posts.")
    future = count("SELECT COUNT(*) c FROM forums_topics WHERE is_future_entry=1",
                   "forums_topics", "is_future_entry")
    if future:
        warn(f"{future} IPS topic(s) are scheduled for future publication; they will be imported "
             f"as already published.")
    # IPS's moderator "Lock topic at" / "Unlock topic at" (topic_close_time / topic_open_time,
    # applied by its scheduled task). Flarum can't lock or unlock a discussion at a set time.
    now = int(time.time())
    for column, what in (("topic_close_time", "lock"), ("topic_open_time", "unlock")):
        n = count(f"SELECT COUNT(*) c FROM forums_topics WHERE {column}>{now}", "forums_topics", column)
        if n:
            warn(f"{n} IPS topic(s) are scheduled to {what} at a later date ({column}). Flarum can't "
                 f"schedule that, so they arrive as they are now; {what} them by hand when it's due.")
    recommended = count("SELECT COUNT(*) c FROM core_content_meta WHERE meta_type='core_FeaturedComments'",
                        "core_content_meta", "meta_type") if src.table_exists("core_content_meta") else 0
    if recommended:
        warn(f"{recommended} IPS repl(y/ies) are recommended by a moderator (shown at the top of their topic). "
             f"Flarum has no equivalent, so they arrive as ordinary replies; the end-of-run report lists "
             f"each one and where it is in Flarum.")
    validating = count("SELECT COUNT(DISTINCT member_id) c FROM core_validating WHERE new_reg=1",
                       "core_validating", "new_reg") if src.table_exists("core_validating") else 0
    if validating:
        warn(f"{validating} IPS member(s) have not finished validating their registration; they "
             f"will be imported as ordinary members. Delete or approve them in IPS first if that "
             f"is not wanted.")
    author_only = src.count("SELECT COUNT(*) c FROM forums_forums f WHERE f.can_view_others=0 AND "
                            "(f.sub_can_post=1 OR EXISTS (SELECT 1 FROM forums_topics t WHERE t.forum_id=f.id))"
                            + (" AND f.club_id IS NULL" if src.column_exists("forums_forums", "club_id") else ""))
    if author_only:
        warn(f"{author_only} IPS forum(s) let members see only the topics they started (\"Users can see "
             f"topics posted by other users?\" off). Flarum can't do that, so those forums will be "
             f"visible only to Admins and to moderators IPS let read every topic there; members lose "
             f"sight of their own topics in them. Grant access in Flarum by hand afterwards if wanted.")
    protected = 0 if not src.column_exists("forums_forums", "password") else src.count("SELECT COUNT(*) c FROM forums_forums f WHERE f.password IS NOT NULL AND "
                          "(f.sub_can_post=1 OR EXISTS (SELECT 1 FROM forums_topics t WHERE t.forum_id=f.id))"
                          + (" AND f.club_id IS NULL" if src.column_exists("forums_forums", "club_id") else ""))
    if protected:
        warn(f"{protected} IPS forum(s) are password-protected. Flarum has no forum passwords, so "
             f"those forums will be visible only to Admins and to the groups IPS let in without the "
             f"password; members who knew it lose access. Grant access in Flarum by hand afterwards "
             f"if wanted.")
    admin_rows = ips_admin_rows(src)
    if admin_rows is not None:
        restricted = sorted(f"{kind} {rid}" for (kind, rid), perms in admin_rows.items() if perms != "*")
        if restricted:
            warn(f"IPS has restricted administrators ({', '.join(restricted)}). Flarum's admins can't be "
                 f"restricted, so their members won't be Flarum admins; make them admins in Flarum by hand "
                 f"if wanted.")
        if admin_rows.get(("group", _IPS_ADMIN_GROUP)) != "*":
            warn(f"IPS group {_IPS_ADMIN_GROUP} (normally Administrators) doesn't have full admin access "
                 f"here, so it won't be merged into Flarum's Admin group; full admins are taken from IPS's "
                 f"administrator list instead.")
    clubs = count("SELECT COUNT(*) c FROM forums_forums WHERE club_id IS NOT NULL", "forums_forums", "club_id")
    if clubs:
        warn(f"{clubs} IPS forum(s) belong to clubs. Clubs have no Flarum equivalent and their "
             f"permissions don't map to groups, so those forums will be visible only to admins.")
    anonymous = AnonymousPosts(src)
    if anonymous:
        log(f"{len(anonymous.posts)} IPS post(s) were made anonymously; they arrive without an author, "
            f"marked 'Originally posted by {anonymous.label}' as IPS shows them, and with no poster IP "
            f"or edit mark. Their real authors (core_anonymous_posts) aren't migrated.")
    for column, what, instead in (
            ("mod_posts", "have their posts held for approval",
             "put them in a group without 'Start discussions/Reply without approval' (flarum/approval)"),
            ("restrict_post", "may not post", "suspend them, or put them in a group that can't post")):
        n = count(f"SELECT COUNT(*) c FROM core_members WHERE {column}=-1 OR {column}>{now}", "core_members", column)
        if n:
            warn(f"{n} IPS member(s) {what} ({column}). Flarum can't do that for one member, so they arrive "
                 f"without it; {instead} in Flarum if needed.")
    member_mods = src.count("SELECT COUNT(*) c FROM core_moderators WHERE type='m'")
    if member_mods and not with_member_moderators:
        warn(f"{member_mods} IPS member(s) are moderators individually rather than through a group; "
             f"they will arrive with no moderation rights unless --with-member-moderators is given.")


def print_diagnostic_report(report: list[dict], state_file: str) -> None:
    """Human-readable end-of-run diagnostics: every code, what it means in
    plain words, and the actual items it fired on. The state file remains
    the complete record, but nothing worth acting on should require querying
    it to discover."""
    if not report:
        log("Diagnostics: none recorded.")
        return

    warnings = [g for g in report if g["severity"] == "warning"]
    infos = [g for g in report if g["severity"] != "warning"]
    total = sum(g["count"] for g in report)
    rule = "─" * 78

    print(file=sys.stderr)
    print(rule, file=sys.stderr)
    print(f" DIAGNOSTICS — {total} event(s): "
          f"{sum(g['count'] for g in warnings)} warning(s), "
          f"{sum(g['count'] for g in infos)} informational", file=sys.stderr)
    print(rule, file=sys.stderr)

    for heading, groups in (("WARNINGS — worth reviewing before going live", warnings),
                             ("INFORMATIONAL — expected/handled, listed for the record", infos)):
        if not groups:
            continue
        print(f"\n{heading}", file=sys.stderr)
        for g in groups:
            explanation = _DIAGNOSTIC_EXPLANATIONS.get(g["code"])
            print(f"\n  [{g['phase']}] {g['code']} × {g['count']}", file=sys.stderr)
            if explanation:
                print(f"      {explanation}", file=sys.stderr)
            for s in g["samples"]:
                where = ""
                if s["source_kind"] and s["source_id"] is not None:
                    where = f"{s['source_kind']} {s['source_id']}: "
                print(f"      · {where}{s['message']}", file=sys.stderr)
            remaining = g["count"] - len(g["samples"])
            if remaining > 0:
                print(f"      · … and {remaining} more (see the state file)", file=sys.stderr)

    print(f"\n  Full detail:  sqlite3 {shlex.quote(state_file)} "
          f"\"SELECT phase,severity,code,source_kind,source_id,message FROM diagnostics\"", file=sys.stderr)
    print(rule, file=sys.stderr)
    print(file=sys.stderr)


def print_required_followups() -> None:
    if not _REQUIRED_FOLLOWUPS:
        return
    rule = "─" * 78
    print(rule, file=sys.stderr)
    print(" REQUIRED — run these in Flarum before treating the import as finished", file=sys.stderr)
    print(rule, file=sys.stderr)
    for command, why in _REQUIRED_FOLLOWUPS:
        print(f"\n  $ {command}\n      {why}", file=sys.stderr)
    print(f"\n{rule}\n", file=sys.stderr)


# One-line plain-English gloss per diagnostic code, printed above that code's
# own per-item messages. Codes with no entry here fall back to just their
# items, which already carry a full sentence each.
_DIAGNOSTIC_EXPLANATIONS = {
    "ips_author_only_forum_restricted":
        "The IPS forum shows members only the topics they started (can_view_others off). Flarum "
        "can't, so its tag was closed to everyone but Admins and the moderators IPS let read all "
        "topics there. Members can no longer see even their own topics in it.",
    "ips_password_forum_restricted":
        "The IPS forum is password-protected. Flarum has no forum passwords, so its tag was closed "
        "to everyone but Admins and the groups IPS let in without the password. Members who knew "
        "the password can no longer see it.",
    "ips_password_category_ignored":
        "An IPS category with a password but no topics: nothing to protect, so it was ignored.",
    "ips_admin_group_not_admin":
        "IPS group 4 is normally Administrators, but here it lacks full admin access, so it became an "
        "ordinary Flarum group; Flarum admins come from IPS's administrator list instead.",
    "ips_admin_restricted_not_admin":
        "A restricted IPS administrator. Flarum's admins can't be restricted, so they were left out of "
        "the Admin group. Make them an admin in Flarum by hand if wanted.",
    "ips_mapped_user_admin_kept":
        "--user-mappings put this IPS member onto a Flarum account that was already an admin (the "
        "installer's, typically), though IPS doesn't make them a full admin. The script doesn't remove "
        "admins it didn't add; demote the account in Flarum if that's wrong.",
    "ips_admin_added":
        "A full IPS administrator through their own admin row or a group other than 4, added to Flarum's "
        "Admin group.",
    "ips_poll_voters_private_sitewide":
        "IPS's 'Allow public polls?' was off, which hides every poll's voters whatever the poll says, "
        "so all polls were imported with private voters.",
    "ips_post_edit_window_differs":
        "IPS sets how long members may edit their own posts per group; Flarum has one setting for "
        "everyone, taken from IPS Members. These groups had another window in IPS.",
    "ips_post_editing_off":
        "IPS Members couldn't edit their own posts; Flarum's allow_post_editing was set to 0. The "
        "admin panel shows 0 as 'Indefinitely', but nobody can edit their own posts.",
    "ips_renaming_window_differs":
        "IPS lets members retitle their own topics for as long as they may edit them, per group; "
        "Flarum's allow_renaming is one setting, taken from IPS Members. These groups had another window.",
    "ips_renaming_off":
        "IPS Members couldn't edit their own topics, so couldn't retitle them; Flarum's allow_renaming "
        "was set to 0. The admin panel shows 0 as 'Indefinitely', but nobody can rename their own discussions.",
    "ips_own_post_removal_differs":
        "IPS sets per group whether members may hide or delete their own replies; Flarum's "
        "allow_hide_own_posts is one setting, taken from IPS Members. These groups had another.",
    "ips_ignore_widened":
        "IPS can ignore a member's posts and their messages separately; fof/ignore-users does both at "
        "once, so these ignores now do a little more than they did.",
    "ips_ignore_signatures_mentions_only":
        "IPS can ignore only a member's signature or mentions; fof/ignore-users can't, so these "
        "weren't imported.",
    "ips_ignore_target_unignorable":
        "IPS ignores members can't make of moderators or of groups set 'cannot be ignored': they "
        "had no effect there, so they weren't imported.",
    "ips_ignore_system_off":
        "IPS's ignore system was switched off. Members got fof/ignore-users' 'Can not be ignored', "
        "so nobody can ignore anyone in Flarum either until an admin changes it.",
    "ips_member_messenger_restricted":
        "IPS can take messaging away from one member; byobu can stop others messaging them but not "
        "them starting messages. Suspend them, or move them to a group without PM rights, if needed.",
    "ips_recommended_reply_not_kept":
        "IPS moderators can recommend replies, shown in a box at the top of the topic; Flarum has no "
        "equivalent, so these arrive as ordinary replies. Link to them from the first post if needed.",
    "ips_signatures_not_shown":
        "IPS wasn't showing these members' signatures (signatures switched off site-wide, their groups "
        "don't allow them, or they hadn't reached the group's post-count or days threshold). They were "
        "imported, and fof/signature shows every stored signature. Use --with-signatures=stored to "
        "import them with fof/signature disabled until you want them shown.",
    "signatures_stored_extension_disabled":
        "--with-signatures=stored: signatures were imported and fof/signature disabled, so none show. "
        "To show them, enable fof/signature in the admin panel, clear the cache, and grant 'Can have "
        "a signature' (Permissions) to the groups that may edit theirs. Don't purge the disabled extension: "
        "that drops the signature column and the signatures in it.",
    "ips_author_only_category_ignored":
        "An IPS category with 'see topics posted by others' off but no topics: the setting has no "
        "effect, so it was ignored.",
    "ips_topic_invalid_first_post":
        "IPS keeps a topic alive when its opening post is hidden; Flarum needs a first post, so the "
        "whole topic (and every reply in it) was dropped. --with-hidden-content imports these instead.",
    "ips_topic_forum_unmapped":
        "The topic's source forum produced no Flarum tag (typically a redirect-only forum).",
    "ips_topic_moved_excluded":
        "A moved/link shell topic that only redirects elsewhere in IPS — no content of its own.",
    "ips_topic_imported_hidden":
        "Hidden in IPS, so imported hidden in Flarum too: out of public listings and counts, "
        "visible and restorable by anyone with the discussion.hide permission.",
    "ips_post_imported_hidden":
        "Hidden in IPS, so imported hidden in Flarum too — moderator-visible and restorable in place.",
    "ips_topic_author_unmapped": "The topic's IPS author was not migrated; imported without an author.",
    "ips_post_author_unmapped":
        "The post's IPS author was not migrated; imported without an author, opening with "
        "\"Originally posted by\" and the name IPS stored with the post.",
    "ips_pm_author_unmapped":
        "The message's IPS author was not migrated; imported without an author, opening with "
        "\"Originally posted by\" and their IPS member name (none if the member was deleted).",
    "ips_username_normalized":
        "Flarum usernames allow only letters, digits, underscore and hyphen. --with-nicknames "
        "(plus the flarum/nicknames extension) preserves the original name as the display name.",
    "ips_member_group_banned":
        "IPS bans a member either directly (temp_ban) or by putting them in a group without 'Can "
        "access site?' (g_view_board), typically a 'Banned' group. Both become a Flarum suspension; "
        "lift it in the user's admin menu if it was not meant as a ban.",
    "ips_user_invalid_email":
        "IPS members with no usable email address cannot become Flarum accounts (email is required "
        "and unique) — their posts still import, attributed to no account.",
    "ips_member_moderator_skipped":
        "Flarum has no per-user permissions. Re-run with --with-member-moderators to give each such "
        "member a hidden group of their own with their moderator abilities, or grant them by hand.",
    "ips_member_moderator_unmapped":
        "The member wasn't migrated (see the users phase), so there was no one to give the rights to.",
    "ips_moderator_wildcard_expanded":
        "IPS stores a sitewide super-moderator as the literal string '*' with no per-forum breakdown. "
        "Expanded to the equivalent per-tag Flarum moderation permissions. Not admin access.",
    "ips_moderator_permissions_mapped":
        "Per-forum IPS moderator capabilities mapped to their Flarum equivalents; anything Flarum has "
        "no equivalent for is left unset.",
    "ips_moderator_permissions_invalid":
        "The IPS moderator permission blob could not be decoded — grant these manually in Flarum.",
    "ips_reaction_unmapped":
        "A reaction whose post or member was not migrated, so there is nothing left to attach it to.",
    "ips_reaction_duplicate":
        "IPS allowed the same member to react twice to the same post with the same reaction "
        "(double-submits); Flarum permits one, so the extra was dropped.",
    "ips_poll_topic_unmapped":
        "An orphaned poll: no surviving IPS topic references it, so it has nowhere to live in Flarum.",
    "ips_pm_too_few_participants":
        "An IPS conversation with fewer than two migratable participants — nothing two-sided left to "
        "recreate as a private discussion.",
    "ips_pm_attachment_copy_failed":
        "The attachment's file is absent from --uploads-root. This is source-data loss, not a "
        "migration failure — the file no longer exists to copy.",
    "ips_attachment_copy_failed":
        "The attachment's file is absent from --uploads-root; the post imported without it.",
    "ips_attachment_markup_unresolved":
        "An attachment reference in the post body pointed at an attachment that could not be "
        "imported; the placeholder was replaced with '[attachment unavailable]'.",
    "ips_post_render_recursion_limit":
        "Post HTML nested too deeply to render structurally; stored as flattened plain text instead.",
    "ips_profile_field_type_unsupported":
        "An IPS profile field type with no plain-text fof/masquerade equivalent (upload, member picker, "
        "address, password, ...); recreate it by hand in Flarum if it matters.",
    "ips_profile_field_restricted_unsupported":
        "A profile field IPS hides from members, skipped rather than imported as public because the "
        "installed fof/masquerade predates restricted fields (3.0.0).",
    "ips_profile_field_restricted":
        "A profile field IPS shows only to staff (and, for 'owner' fields, the member themselves), "
        "imported as a fof/masquerade restricted field: visible to admins plus the migrated IPS "
        "moderator groups, hidden from everyone else.",
    "ips_profile_url_rejected":
        "A URL-type profile answer that is not an http(s) link; fof/masquerade would render it as a "
        "clickable href, so it was not imported.",
    "ips_topic_tag_below_min_count":
        "A topic tag used on fewer topics than --topic-tag-min-count — most real topic tags are "
        "one-off typos/jokes, and flarum/tags shows every secondary tag in an unbounded, "
        "guest-visible cloud with no cap of its own, so importing all of them pollutes it.",
}


def test_counts(src: MySQLConn, include_hidden: bool = False) -> dict[str, int]:
    states = topic_states_sql(include_hidden)
    candidate = src.count(f"SELECT COUNT(*) c FROM forums_topics WHERE approved IN ({states})")
    selected_topics = src.count(selected_topics_count_query(include_hidden))
    return {
        "groups": src.count("SELECT COUNT(*) c FROM core_groups"),
        "users": src.count("SELECT COUNT(*) c FROM core_members WHERE member_id > 0"),
        "categories": src.count("SELECT COUNT(*) c FROM forums_forums"),
        "approved_topics": candidate,
        "topics_selected": selected_topics,
        "excluded_topics": candidate - selected_topics,
        "posts_selected": src.count(posts_count_query(include_hidden)),
        "attachments_selected": src.count(f"SELECT COUNT(*) c FROM ({attachments_query(include_hidden)}) x"),
    }


# ───────────────────────────── CLI ──────────────────────────────────────────

# The optional imports --with-recommended turns on, by the name --with-NAME and --without use.
# Every one checks the target for its extension's tables and skips, with a warning, when they're
# missing, so the preset is safe on any Flarum install. Signatures come in as --with-signatures=stored
# (fof/signature left switched off). Left out on purpose, so each has to be asked for by name:
# --with-member-moderators (makes a group per moderator), --with-post-ip (personal data) and
# --with-mail-settings (real email).
RECOMMENDED_IMPORTS = (
    "private-messages", "hidden-content", "reactions", "polls", "topic-tags", "view-counts",
    "custom-emoji", "nicknames", "signatures", "profile-fields", "cover-photos", "ignored-users",
    "read-state", "subscriptions", "notifications", "reports", "best-answers", "warnings",
)


class _HelpFormatter(argparse.RawDescriptionHelpFormatter):
    """Adds "(default: …)" to an option's help only where the default says something."""

    def _get_help_string(self, action: argparse.Action) -> str:
        text = action.help or ""
        if (action.option_strings and not action.required and "default" not in text
                and action.default not in (None, False, "", [], argparse.SUPPRESS)):
            text += " (default: %(default)s)"
        return text


def build_arg_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        prog="ipb_to_flarum.py",
        description="Migrate an IP.Board / Invision Community 4.x/5.x forum into Flarum 2.0.\n"
                    "Full documentation: README.md, next to this script.",
        formatter_class=_HelpFormatter,
        epilog="examples:\n"
               "  # Check both databases and see what would be imported; writes nothing.\n"
               "  python3 ipb_to_flarum.py --src-database ips --dst-database flarum --test\n"
               "\n"
               "  # A full migration.\n"
               "  python3 ipb_to_flarum.py --src-database ips --dst-database flarum \\\n"
               "      --uploads-root /var/www/ips/uploads --public-path /var/www/flarum/public \\\n"
               "      --base-url https://forum.example.org --with-recommended\n"
               "\n"
               "Re-running the same command after a crash or Ctrl-C resumes where it stopped.\n"
               "When it finishes, run the follow-up commands it prints (such as php flarum cache:clear).",
    )

    s = p.add_argument_group("IP.Board database (source)")
    s.add_argument("--src-host", default="127.0.0.1", metavar="HOST", help="Server")
    s.add_argument("--src-port", type=int, default=3306, metavar="PORT", help="Port")
    s.add_argument("--src-database", required=True, metavar="NAME", help="Database name (required)")
    s.add_argument("--src-user", default="root", metavar="USER", help="User")
    s.add_argument("--src-password", default="", metavar="PASSWORD", help="Password (default: none)")

    d = p.add_argument_group("Flarum database (target)")
    d.add_argument("--dst-host", default="127.0.0.1", metavar="HOST", help="Server")
    d.add_argument("--dst-port", type=int, default=3306, metavar="PORT", help="Port")
    d.add_argument("--dst-database", required=True, metavar="NAME",
                   help="Database name (required). Best a fresh Flarum install")
    d.add_argument("--dst-user", default="root", metavar="USER", help="User")
    d.add_argument("--dst-password", default="", metavar="PASSWORD", help="Password (default: none)")

    fs = p.add_argument_group("files and addresses")
    fs.add_argument("--uploads-root", default=None, metavar="DIR",
                    help="IP.Board's uploads/ folder. Copying attachments, avatars and the old forum's "
                         "other images needs both this and --public-path")
    fs.add_argument("--public-path", default=None, metavar="DIR",
                    help="Flarum's public/ folder, where the files are copied to")
    fs.add_argument("--base-url", default="", metavar="URL",
                    help="The Flarum forum's address, e.g. https://forum.example.org, for attachment "
                         "addresses and for links to the old forum's pages, which are pointed at their "
                         "Flarum equivalents. Without it those addresses are relative")
    fs.add_argument("--ips-url", default=None, metavar="URL",
                    help="The old forum's address, when Flarum won't be taking it over (e.g. a test "
                         "site). Links members pasted to it are pointed at the matching Flarum page; "
                         "one with no Flarum equivalent keeps its text without the dead link. Defaults "
                         "to --base-url; --ips-url '' leaves such links alone")
    fs.add_argument("--favicon", default=None, metavar="FILE",
                    help="An image (any format Pillow reads, .ico included) to set as Flarum's favicon. "
                         "Needs Pillow")
    fs.add_argument("--skip-attachments", action="store_true",
                    help="Don't copy attachments; posts lose their references to them")
    fs.add_argument("--skip-avatars", action="store_true", help="Don't copy members' avatars")
    fs.add_argument("--skip-linked-uploads", action="store_true",
                    help="Don't copy images that posts show straight from the old uploads/ folder "
                         "rather than as attachments (pasted from another post, or old IPS 3 "
                         "addresses). They then show as the file name, or keep pointing at the old "
                         "forum")
    fs.add_argument("--max-attachment-mb", type=int, default=64, metavar="MB",
                    help="Skip attachments larger than this")

    imp = p.add_argument_group(
        "what to import",
        "Groups, members, forums (as tags) and their permissions, topics, posts, attachments,\n"
        "avatars and forum rules are always imported; the rest is chosen here. An option that\n"
        "needs a Flarum extension skips, with a warning, if the extension isn't installed.")
    imp.add_argument("--with-recommended", action="store_true",
                     help="Everything below except the last four, which must be asked for by name; "
                          "signatures as --with-signatures=stored")
    imp.add_argument("--without", default="", metavar="NAME,...",
                     help="With --with-recommended: leave these out, named as below without --with-, "
                          "e.g. --without view-counts,hidden-content")
    imp.add_argument("--with-private-messages", action="store_true",
                     help="Conversations, as private discussions. Needs fof/byobu")
    imp.add_argument("--with-hidden-content", action="store_true",
                     help="Topics and posts a moderator hid, kept hidden in Flarum: moderators see "
                          "them and can restore them. Without it they're left out, and so is any "
                          "topic whose first post is hidden. Content awaiting approval or queued "
                          "for deletion is never imported")
    imp.add_argument("--with-reactions", action="store_true",
                     help="The site's reactions and who gave them; each reaction gets the closest "
                          "emoji. Needs fof/reactions")
    imp.add_argument("--with-polls", action="store_true", help="Polls. Needs fof/polls")
    imp.add_argument("--with-topic-tags", action="store_true",
                     help="Topics' free-form tags, as secondary tags. See --topic-tag-min-count")
    imp.add_argument("--with-view-counts", action="store_true",
                     help="Topics' view counts. Needs michaelbelgium/flarum-discussion-views")
    imp.add_argument("--with-custom-emoji", action="store_true",
                     help="The site's emoticon images, as custom emoji. Needs "
                          "pianotell/flarum-ext-flamoji 2.6.1+, enabled as pianotell-flamoji. Without "
                          "it, common emoticons become the matching standard emoji and the rest stay "
                          "as text")
    imp.add_argument("--with-nicknames", action="store_true",
                     help="Keep display names exactly as they were, and show them. Flarum usernames "
                          "allow only A-Z, a-z, 0-9, _ and -, so without it 'Jane Smith' shows as "
                          "'Jane_Smith'. Needs flarum/nicknames enabled (it ships with Flarum)")
    imp.add_argument("--with-signatures", nargs="?", const="enabled", choices=["enabled", "stored"],
                     default=None, metavar="stored",
                     help="Members' signatures, and switch fof/signature on, which shows every "
                          "signature, including ones IP.Board wasn't showing. --with-signatures=stored "
                          "imports them but leaves fof/signature off for an admin to enable. Needs "
                          "fof/signature")
    imp.add_argument("--with-profile-fields", action="store_true",
                     help="Custom profile fields and members' answers. Needs fof/masquerade (3.0+ "
                          "for staff-only fields)")
    imp.add_argument("--with-cover-photos", action="store_true",
                     help="Members' profile cover photos. Needs ernestdefoe/backdrop")
    imp.add_argument("--with-ignored-users", action="store_true",
                     help="Members' ignore lists. Needs fof/ignore-users")
    imp.add_argument("--with-read-state", action="store_true",
                     help="Which topics each member has read")
    imp.add_argument("--with-subscriptions", action="store_true",
                     help="Followed topics (flarum/subscriptions, enabled by default), forums (needs "
                          "fof/follow-tags) and members (needs ianm/follow-users)")
    imp.add_argument("--with-best-answers", action="store_true",
                     help="Best answers and solved topics, and Q&A forums. Needs fof/best-answer")
    imp.add_argument("--with-warnings", action="store_true",
                     help="Members' warnings, with their notes. Needs fof/moderator-warnings")
    imp.add_argument("--with-notifications", action="store_true",
                     help="Members' notifications (IP.Board keeps 90 days' worth) of quotes, mentions "
                          "and reactions; reactions need --with-reactions. See --notification-types")
    imp.add_argument("--with-reports", action="store_true",
                     help="Open reports (new or under review), as flags on the reported posts. Needs "
                          "flarum/flags (it ships with Flarum)")
    imp.add_argument("--with-member-moderators", action="store_true",
                     help="Members who are moderators in their own right, not through a group: each "
                          "gets a hidden group holding their moderator abilities, as Flarum gives "
                          "permissions only to groups. Without it they lose those abilities. "
                          "--with-recommended leaves it out")
    imp.add_argument("--with-birthdays", action="store_true",
                     help="Members' birthdays, hidden: only the member sees theirs. It's personal "
                          "data, so --with-recommended leaves it out. Needs datlechin/flarum-birthdays")
    imp.add_argument("--with-post-ip", action="store_true",
                     help="Each post's IP address, which staff with the 'view IP addresses' permission "
                          "see. It's personal data, so --with-recommended leaves it out")
    imp.add_argument("--with-mail-settings", action="store_true",
                     help="IP.Board's SMTP settings and from address, and switch Flarum to sending real "
                          "email. For the final migration only: on a test copy, members would get "
                          "email from it. --with-recommended leaves it out")

    conv = p.add_argument_group("how things are converted")
    conv.add_argument("--content-mode", choices=["rich-editable", "rich", "plain"], default="rich-editable",
                      help="'rich-editable' converts formatting to Flarum's stored format and records the "
                           "Markdown each piece would be typed as, so a post keeps its formatting when "
                           "edited in Flarum. 'rich' leaves that out: it displays the same, but editing a "
                           "post can lose its formatting; a fallback. 'plain' stores the text alone")
    conv.add_argument("--https-images", action="store_true",
                      help="Store images' http:// addresses as https://. Browsers on an https forum "
                           "load them over https anyway, so this mostly tidies the stored posts. "
                           "Links are left alone")
    conv.add_argument("--merge-tags-by-name", action="store_true",
                      help="Reuse a Flarum tag that has a forum's name (such as the pre-installed "
                           "'General') instead of adding a second one")
    conv.add_argument("--merge-single-forum-categories", action="store_true",
                      help="Make a category that holds just one forum of the same name (e.g. Staff > "
                           "Staff) a single tag, instead of a parent and a child tag of one name")
    conv.add_argument("--default-tag-colour", "--default-tag-color", dest="default_tag_colour",
                      default=_DEFAULT_TAG_COLOR, metavar="HEX",
                      help="Colour for the tags of forums that have none, which is most of them")
    conv.add_argument("--topic-tag-min-count", type=int, default=1, metavar="N",
                      help="With --with-topic-tags: import only tags used on at least N topics. On "
                           "most forums the bulk of free-form tags are one-off typos or jokes, which "
                           "Flarum would list on its tags page; 2 is a good choice")
    conv.add_argument("--notification-types", default=",".join(NOTIFICATION_TYPES), metavar="TYPE,...",
                      help="With --with-notifications: which kinds, of " + ", ".join(NOTIFICATION_TYPES)
                           + ". 'quote,mention' leaves out reactions, which Flarum notifies one by one "
                             "where IP.Board grouped them")
    conv.add_argument("--prefer-standard-emojis", action="store_true",
                      help="With --with-custom-emoji: skip a custom emoticon whose shortcode (such as "
                           "':)') has a standard emoji, and use the standard one")
    conv.add_argument("--public-birthdays", action="store_true",
                      help="With --with-birthdays: show them to everyone, as IP.Board did, when its "
                           "birthday setting was public. Without IP.Board's public setting it does "
                           "nothing")
    conv.add_argument("--keep-custom-emoji", default=None, metavar="SHORTCODES",
                      help="With --prefer-standard-emojis: shortcodes to import as custom emoji "
                           "anyway, comma-separated, e.g. ':),:lol:'")
    conv.add_argument("--user-mappings", default=None, metavar="JSON",
                      help='Merge members into existing Flarum accounts instead of creating new ones: '
                           'a JSON object {"ips_member_id": flarum_user_id}, or @file.json')

    perm = p.add_argument_group("permissions")
    perm.add_argument("--min-posts-groups", default="auto", metavar="auto|off|N,N,...[+]",
                      help="IP.Board can keep members out of a forum, or stop them posting there, "
                           "until they have N posts; Flarum can't. 'auto' makes a hidden group for "
                           "each minimum the site uses ('15+ posts'), puts each member in the groups their post count "
                           "reaches, and gives those forums to the group instead of Members. A list "
                           "such as 10,25,40 uses those thresholds, rounding each forum's minimum up; "
                           "if a forum's is above the highest, the run asks before lowering it, and "
                           "stops if you say no or --yes stops it asking (a '+' after the highest "
                           "lowers without asking). 'off' drops the minimums. "
                           "Members aren't moved between the groups after the migration. --test "
                           "prints the plan")
    perm.add_argument("--min-posts-forum", action="append", default=[], metavar="FORUM=VIEW[/POST]",
                      help="Change one forum's minimums first. FORUM is its id or URL name; VIEW the "
                           "posts needed to see it; POST, to start topics or reply (as on IP.Board if "
                           "left out); 0 removes the minimum. Repeatable, e.g. --min-posts-forum "
                           "general-chat=10 --min-posts-forum 12=10/20")
    perm.add_argument("--guests-see-reactions", action="store_true",
                      help="Let guests see who reacted to a post, if IP.Board's Guests group could see "
                           "who gave reputation. Otherwise only logged-in groups can")

    run = p.add_argument_group("running")
    run.add_argument("--test", action="store_true",
                     help="Check both databases and print what would be imported; write nothing")
    run.add_argument("--yes", action="store_true", help="Don't ask before writing")
    run.add_argument("--state-file", default="./ipb_flarum_import_state.sqlite3", metavar="FILE",
                     help="Where progress is recorded, so a re-run resumes. It belongs to one target "
                          "database: the run stops if they don't match")
    run.add_argument("--plugin", action="append", default=[], metavar="FILE",
                     help="Load a plug-in for a site's own Flarum extensions (see README.md). "
                          "Repeatable. It runs with this script's rights: load only files you trust")
    run.add_argument("--run-tag", default=None, metavar="NAME",
                     help="Name used in copied files' paths (default: from --src-database)")
    run.add_argument("--allow-non-utc-target", action="store_true",
                     help="Run even though the target MySQL server isn't on UTC (not recommended: "
                          "dates near daylight-saving changes can fail or be stored wrong)")
    return p


def apply_recommended(args: argparse.Namespace) -> None:
    """Resolves --with-recommended/--without onto the individual --with-* options. An option given
    by name stays on, --without or not; --with-signatures given by name keeps its own mode."""
    without = {n.strip() for n in args.without.split(",") if n.strip()}
    unknown = without - set(RECOMMENDED_IMPORTS)
    if unknown:
        die(f"--without takes names from {', '.join(RECOMMENDED_IMPORTS)}; got {', '.join(sorted(unknown))}.")
    if without and not args.with_recommended:
        die("--without only applies with --with-recommended.")
    if not args.with_recommended:
        return
    for name in RECOMMENDED_IMPORTS:
        if name in without:
            continue
        if name == "signatures":
            args.with_signatures = args.with_signatures or "stored"
        else:
            setattr(args, "with_" + name.replace("-", "_"), True)

def main(argv: Optional[list[str]] = None) -> None:
    args = build_arg_parser().parse_args(argv)
    explicit_mappings = parse_user_mappings(args.user_mappings)
    run_tag = args.run_tag or (slugify(args.src_database) or "ips")[:40]

    if not re.match(r"^#?[0-9a-fA-F]{6}$", args.default_tag_colour):
        die(f"--default-tag-colour must be a 6-digit hex color (e.g. '#4d698e'), got "
            f"'{args.default_tag_colour}'.")
    if not args.default_tag_colour.startswith("#"):
        args.default_tag_colour = "#" + args.default_tag_colour
    set_ips_site_url(args.base_url if args.ips_url is None else args.ips_url)
    set_upgrade_http_images(args.https_images)
    apply_recommended(args)
    load_plugins(args.plugin)
    unknown = set(args.notification_types.split(",")) - set(NOTIFICATION_TYPES)
    if unknown:
        die(f"--notification-types takes {', '.join(NOTIFICATION_TYPES)}; got {', '.join(sorted(unknown))}.")

    log(f"Connecting to source (IPS) database {args.src_database}@{args.src_host}:{args.src_port}...")
    src = MySQLConn(args.src_host, args.src_port, args.src_user, args.src_password, args.src_database, "source")
    log(f"Connecting to target (Flarum) database {args.dst_database}@{args.dst_host}:{args.dst_port}...")
    # autocommit=False: a standard-durability MySQL server fsyncs (and, with
    # binlog on, fsyncs *twice*) on every autocommit'ed statement — batching
    # writes into transactions that get committed every few hundred rows
    # (see checkpoint()) measured 100x+ faster for this tool's insert-heavy
    # workload than the pymysql default.
    dst = MySQLConn(args.dst_host, args.dst_port, args.dst_user, args.dst_password, args.dst_database, "target",
                     autocommit=False)

    run_preflight(src, dst, args.with_member_moderators)
    archived_posts = configure_posts_source(src)
    if archived_posts:
        log(f"Reading {archived_posts} archived post(s) from forums_archive_posts as well as forums_posts.")
    check_target_time_zone(dst, args.allow_non_utc_target)
    counts = test_counts(src, args.with_hidden_content)
    log("Preflight OK. Source counts: " + json.dumps(counts))
    try:
        min_post_plan = plan_min_post_groups(src, args.min_posts_groups,
                                             parse_min_posts_forum_overrides(args.min_posts_forum))
    except ValueError as e:
        src.close()
        dst.close()
        die(str(e))
    plan_lines = describe_min_post_plan(min_post_plan)
    if plan_lines:
        log("Minimum-post forums (--min-posts-groups " + args.min_posts_groups + "):")
        for line in plan_lines:
            log("  " + line)
    if not confirm_min_post_caps(min_post_plan, args.min_posts_groups, args.test, args.yes):
        src.close()
        dst.close()
        die("Stopped before writing anything.")

    if args.test:
        src.close()
        dst.close()
        return

    uploads_root_real = None
    if args.uploads_root:
        try:
            uploads_root_real = validate_uploads_root(args.uploads_root)
        except RuntimeError as e:
            die(str(e))
    elif not (args.skip_attachments and args.skip_avatars):
        warn("--uploads-root not given: attachments and avatars will be skipped.")
    if uploads_root_real and not args.public_path:
        warn("--public-path not given: attachments and avatars will be skipped (nowhere to copy files to).")

    if not args.yes:
        answer = input(
            f"\nThis will WRITE into the Flarum database '{args.dst_database}' at {args.dst_host}. "
            "Import into a FRESH Flarum install for the cleanest result. Continue? [y/N] "
        )
        if answer.strip().lower() not in ("y", "yes"):
            log("Aborted.")
            src.close()
            dst.close()
            return

    state = StateStore(args.state_file)
    linked_uploads = not args.skip_linked_uploads and bool(uploads_root_real) and bool(args.public_path)
    if linked_uploads:
        set_linked_uploads_root(uploads_root_real)   # for the cleaner: see _filestore_image_url()
    check_state_matches_target(dst, state)
    started = time.time()
    try:
        group_map = with_retries(migrate_groups, src, dst, state)
        user_map = with_retries(migrate_users, src, dst, state, explicit_mappings, args.with_nicknames)
        with_retries(migrate_memberships, src, state, dst, group_map, user_map)
        with_retries(migrate_member_preferences, src, dst, state, user_map)
        if args.with_ignored_users:
            with_retries(migrate_ignored_users, src, dst, state, user_map)
        member_mod_groups = with_retries(migrate_member_moderators, src, dst, state, user_map,
                                         args.with_member_moderators)
        tag_map, roots, positions, forums, order = with_retries(migrate_tags, src, dst, state,
                                                                 args.merge_tags_by_name, args.default_tag_colour,
                                                                 args.merge_single_forum_categories)
        with_retries(migrate_permissions, src, dst, state, group_map, tag_map, forums, roots,
                     args.guests_see_reactions, member_mod_groups, args.with_signatures)
        # After permissions: moves Members' grants on the restricted tags.
        with_retries(migrate_min_post_groups, src, dst, state, min_post_plan, tag_map, user_map)

        # Must precede every phase that renders content (custom emoji, posts,
        # signatures, private messages): it decides how tables are rendered.
        with_retries(configure_formatting_plugins, dst)

        if args.with_custom_emoji:
            keep_custom = {s.strip() for s in (args.keep_custom_emoji or "").split(",") if s.strip()}
            with_retries(migrate_custom_emoji, src, dst, state,
                         uploads_root_real if args.public_path else None, args.public_path,
                         args.prefer_standard_emojis, keep_custom)

        attachments_by_post, previews = with_retries(
            migrate_attachments, src, dst, state, args,
            uploads_root_real if args.public_path else None, run_tag, user_map,
            args.with_hidden_content,
        )
        topic_map = with_retries(migrate_topics, src, dst, state, user_map, tag_map, roots,
                                 args.with_hidden_content)
        post_map = with_retries(migrate_posts, src, dst, state, topic_map, user_map,
                                 attachments_by_post, previews, args.content_mode,
                                 args.with_hidden_content, args.with_post_ip)
        with_retries(report_recommended_replies, src, dst, state, post_map)
        if args.with_view_counts:
            with_retries(migrate_view_counts, src, dst, state, topic_map)
        with_retries(migrate_forum_rules, src, dst, state, tag_map, roots, args.content_mode)
        topic_tag_ids: list[int] = []
        if args.with_topic_tags:
            topic_tag_ids = with_retries(migrate_topic_tags, src, dst, state, topic_map,
                                          args.default_tag_colour, args.topic_tag_min_count)
        if args.with_subscriptions:
            with_retries(migrate_subscriptions, src, dst, state, user_map, topic_map)
            with_retries(migrate_forum_follows, src, dst, state, user_map, tag_map)
            with_retries(migrate_member_follows, src, dst, state, user_map)
        if args.with_best_answers:
            with_retries(migrate_best_answers, src, dst, state, post_map, topic_map, tag_map)
        if args.with_birthdays:
            with_retries(migrate_birthdays, src, dst, state, user_map, args.public_birthdays)
        with_retries(migrate_avatars, src, state, user_map, args,
                     uploads_root_real if args.public_path else None, run_tag, dst)
        if args.with_cover_photos:
            with_retries(migrate_cover_photos, src, dst, state, user_map, args.public_path, uploads_root_real)
        with_retries(migrate_favicon, dst, state, args)
        if args.with_mail_settings:
            with_retries(migrate_mail_settings, src, dst, state)

        _PLUGINS["context"] = PluginContext(args, uploads_root_real if args.public_path else None,
                                            args.public_path, user_map, post_map)
        if args.with_reactions:
            with_retries(migrate_reactions, src, dst, state, post_map, user_map,
                         uploads_root_real if args.public_path else None, args.public_path)
            run_plugin_phases("reactions", src, dst, state)
        if args.with_polls:
            with_retries(migrate_polls, src, dst, state, post_map, user_map)
        if args.with_profile_fields:
            field_map = with_retries(migrate_profile_fields, src, dst, state, group_map, member_mod_groups)
            with_retries(migrate_profile_answers, src, dst, state, user_map, field_map)
        if args.with_signatures:
            with_retries(migrate_signatures, src, dst, state, user_map, args.content_mode, args.with_signatures)
        if args.with_private_messages:
            with_retries(migrate_private_messages, src, dst, state, args, user_map, post_map,
                         uploads_root_real if args.public_path else None, run_tag, args.content_mode)
        if args.with_reports:
            with_retries(migrate_reports, src, dst, state, user_map, post_map, topic_map)
        if args.with_warnings:
            with_retries(migrate_warnings, src, dst, state, user_map, post_map, args.content_mode)
        if args.with_notifications:
            with_retries(migrate_notifications, src, dst, state, user_map, post_map,
                         args.notification_types.split(","))
        # After every phase that writes converted content (posts, signatures, PMs).
        with_retries(resolve_internal_links, src, dst, state, topic_map, post_map, tag_map, user_map,
                     args.base_url)
        if linked_uploads:
            with_retries(migrate_linked_uploads, src, dst, state, args.public_path,
                         uploads_root_real, run_tag, args.base_url,
                         int(args.max_attachment_mb * 1024 * 1024))
        if args.with_read_state:
            with_retries(migrate_read_state, src, dst, state, user_map, topic_map)

        # After every phase that writes group_permission (permissions, profile fields).
        with_retries(finalize_permissions, dst, state)
        with_retries(finalize_counts, dst, topic_map, user_map, tag_map, topic_tag_ids)
    except Exception:
        warn(f"Import failed. Completed work is checkpointed in {args.state_file} — "
             f"fix the underlying issue and re-run the same command to resume.")
        raise
    finally:
        report = state.report()
        state.close()
        src.close()
        dst.close()

    elapsed = time.time() - started
    log(f"Import complete in {elapsed:.1f}s.")
    print_diagnostic_report(report, args.state_file)
    print_required_followups()
    log("Next: spot-check a handful of migrated discussions in Flarum, especially rich-text "
        "formatting and any attachments/avatars — see 'Known limitations' in README.md.")


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        print()
        die("Interrupted.")
    except SystemExit:
        raise
    except Exception:  # noqa: BLE001
        import traceback
        traceback.print_exc()
        sys.exit(1)

