"""Attempts (docs/spec.md §3): failed or partial proof attempts, kept apart from proofs.

Not content-addressed (`att:<uuid>`), not covered by trust levels. Stored in SQLite.
"""
import json
import sqlite3
import uuid
from datetime import datetime, timezone

SCHEMA = """
create table if not exists attempts (
  id text primary key,
  stmt_id text not null,
  strategy text not null,
  stuck_goals text not null,              -- JSON array of strings
  rejected_counterexamples text not null, -- JSON array of strings
  model text not null,
  timestamp text not null
);
create index if not exists attempts_stmt on attempts(stmt_id);
"""


class Attempts:
    def __init__(self, path: str):
        self.db = sqlite3.connect(path, check_same_thread=False)
        self.db.executescript(SCHEMA)

    def record(self, stmt_id: str, strategy: str, stuck_goals: list[str],
               rejected_counterexamples: list[str], model: str) -> str:
        aid = f"att:{uuid.uuid4()}"
        self.db.execute(
            "insert into attempts values (?, ?, ?, ?, ?, ?, ?)",
            (aid, stmt_id, strategy, json.dumps(stuck_goals, ensure_ascii=False),
             json.dumps(rejected_counterexamples, ensure_ascii=False), model,
             datetime.now(timezone.utc).isoformat(timespec="seconds")))
        self.db.commit()
        return aid

    def list(self, stmt_id: str, limit: int = 20) -> list[dict]:
        rows = self.db.execute(
            "select id, strategy, stuck_goals, rejected_counterexamples, model, timestamp "
            "from attempts where stmt_id = ? order by timestamp desc limit ?", (stmt_id, limit))
        return [{"id": r[0], "strategy": r[1], "stuck_goals": json.loads(r[2]),
                 "rejected_counterexamples": json.loads(r[3]), "model": r[4], "timestamp": r[5]}
                for r in rows]
