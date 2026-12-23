"""Check finished rebuild jobs again: receipts, plan, sources and every object. Read only, no lock.

    REBUILD=... python3 -B receipts.py <meta/full> <objects folder> [<build/kernel-run> of the second kernel]

With the third argument it also compares each receipt with the copy that the second kernel's binding holds.
"""
import gzip, json, os, sys
from collections import Counter
from hashlib import sha256
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(os.environ["REBUILD"]) / "ci/full"))
import common  # noqa: E402

meta, objects = map(Path, sys.argv[1:3])
plan, pin = common.load(meta), common.filehash(meta / "plan.json")
table = {m.name: m for m in plan.modules}
made, used, seals = {}, [], {}
for path in sorted(objects.glob("*/receipt.json")):
    raw = path.read_bytes()
    r = json.loads(raw)
    job, own = r["job"], {m.name for m in plan.of(r["job"])}
    assert r["status"] == "PASS" and r["plan"] == pin and set(r["modules"]) == own, job
    files = 0
    for name, row in r["modules"].items():
        base = path.parent / "lib" / common.source_path(name)
        have = {s: common.filehash(base.with_suffix(s)) for s in common.SUFFIXES if base.with_suffix(s).is_file()}
        assert have == row["objects"] and ".olean" in have and row["source"] == table[name].sha256, name
        assert row["replay_s"] > 0 and row["build_s"] > 0, name
        made[name], files = have, files + len(have)
    assert files == sum(p.is_file() for p in (path.parent / "lib").rglob("*")), "extra files in " + job
    used.append((job, r["used"]))
    seals[job] = sha256(raw).hexdigest()
    print(job, r["platform"], r["tools"], len(own), "modules", files, "objects,", sum(row.get("alone", False) for row in
          r["modules"].values()), "repeated alone, peak", max(x["peak_mb"] for x in r["modules"].values()), "MB,", seals[job])
for job, rows in used:
    for name, d in rows.items():
        assert name not in made or made[name] == d, (job, name)
missing = {m.job for m in plan.modules} - seals.keys()
print("jobs without a receipt here:", len(missing))
if sys.argv[3:]:
    bound = Counter()
    for path in Path(sys.argv[3]).glob("binding/jobs/*.json.gz"):
        r = json.loads(gzip.decompress(path.read_bytes()))["receipt"]
        same = r == json.loads(next(p for p in objects.glob("*/receipt.json") if json.loads(p.read_bytes())["job"] == r["job"]).read_bytes())
        bound["same" if same else "DIFFERENT"] += 1
    print("receipts held by the second kernel's binding:", dict(bound))
    sys.exit("DIFFERENT" in bound)
