"""Temporary, one-run-only index for declarations accepted on previous pages.

Only the reference and the current piece need to reside in memory. An empty
database is mandatory. A failed page never creates any entries in it.
"""

import json
from hashlib import sha256
import sqlite3

from prepare import require


def encode(obj):
    return json.dumps(obj, ensure_ascii=False, separators=(",", ":"))


def name_inventory(rows):
    """Canonical JSON component arrays, ordered by bytes. No local indices."""
    proofs = sha256()
    all_names = sha256()
    for name, kind in rows:
        line = name.encode() + b"\n"
        all_names.update(kind.encode() + b" " + line)
        if kind == "thm":
            proofs.update(line)
    return dict(
        theorem_names_sha256=proofs.hexdigest(), declaration_names_sha256=all_names.hexdigest()
    )


class Ledger:
    def __init__(self, path):
        require(not path.exists(), "refusing to reuse an earlier proof ledger")
        self.db = sqlite3.connect(path)
        self.db.execute("PRAGMA cache_size=-16384")
        self.db.execute("PRAGMA temp_store=FILE")
        self.db.execute(
            "CREATE TABLE accepted(name TEXT PRIMARY KEY, kind TEXT NOT NULL, "
            "signature TEXT NOT NULL, body TEXT NOT NULL, owner INTEGER) WITHOUT ROWID"
        )

    def earlier(self, keys):
        ref = {}
        owners = {}
        for name in keys:
            row = self.db.execute(
                "SELECT kind,signature,body,owner FROM accepted WHERE name=?", (encode(name),)
            ).fetchone()
            if row:
                ref[name] = row[:3]
                if row[0] == "thm":
                    require(type(row[3]) is int and row[3] >= 0, "theorem missing owner")
                    owners[name] = row[3]
        return ref, owners

    def add(self, ref, existing, owners):
        with self.db:
            self.db.executemany(
                "INSERT INTO accepted VALUES (?,?,?,?,?)",
                (
                    (encode(k), *v, owners[k] if v[0] == "thm" else None)
                    for k, v in ref.items()
                    if k not in existing
                ),
            )

    def inventory(self):
        # The JSON encoding of an entire component array cannot be a strict
        # prefix of any other such encoding. This agrees with union_digest.
        h = sha256()
        for key, *v in self.db.execute(
            "SELECT name,kind,signature,body FROM accepted ORDER BY name"
        ):
            h.update(encode([json.loads(key), *v]).encode() + b"\n")
        return h.hexdigest()

    def stats(self):
        counts = dict(self.db.execute("SELECT kind,count(*) FROM accepted GROUP BY kind"))
        axioms = [
            tuple(json.loads(x))
            for (x,) in self.db.execute("SELECT name FROM accepted WHERE kind='axiom'")
        ]
        return counts, axioms

    def names(self):
        return name_inventory(self.db.execute("SELECT name,kind FROM accepted ORDER BY name"))

    def close(self):
        self.db.close()
