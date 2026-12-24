"""NanoDa computes these functions itself and does not compare the definitions in the export (see nano_cases.py).
Compare them in all finished pages with a fresh export of Init alone.

    SPLIT=... CARGO_TARGET_DIR=... python3 -B primitives.py <Lean prefix> <folder with LeanExport/Basic.olean>
        <build/kernel-run> <scratch folder>
"""
import gzip, json, os, subprocess, sys
from pathlib import Path

sys.dont_write_bytecode = True
S = Path(os.environ["SPLIT"])
sys.path.insert(0, str(S))
import verify  # noqa: E402

prefix, exporter, base, d = (Path(p).resolve() for p in sys.argv[1:5])
d.mkdir(parents=True, exist_ok=True)
NAMES = """Nat Nat.zero Nat.succ Nat.add Nat.sub Nat.mul Nat.div Nat.mod Nat.gcd Nat.beq Nat.ble Nat.land Nat.lor Nat.xor
Nat.shiftLeft Nat.shiftRight Nat.pow Nat.log2 Nat.pred Nat.bitwise Bool Bool.true Bool.false List List.nil List.cons
Char Char.ofNat String String.ofList OfNat.ofNat instOfNatNat UInt32 Fin BitVec""".split()
env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")} | dict(
    LEAN_PATH=str(exporter), LEAN_NUM_THREADS="1", PATH=f"{prefix}/bin:{os.environ['PATH']}")
with (d / "init.ndjson").open("wb") as f:
    subprocess.run([prefix / "bin/lean", "-j1", "-M12000", "--run", S / "Export.lean", "Init", "--",
                    "Quot", "Quot.mk", "Quot.lift", "Quot.ind", *NAMES], env=env, check=True, stdout=f)
own, _ = verify.read_catalog(d / "init.ndjson", d, "init", verify.digest(d / "init.ndjson"), piece=True)
seen, bad, pages = {}, [], 0
for path in sorted([*base.glob("proof/*/reference.json.gz"), *base.glob("workers/*/proof/*/reference.json.gz")]):
    pages += 1
    for name, *rest in json.loads(gzip.decompress(path.read_bytes())):
        n = tuple(name)
        if n in own:
            # A theorem of Init may be only assumed here. Then the page holds its type and another body.
            full = rest[0] == own[n][0]
            if (tuple(rest) if full else rest[1]) != (own[n] if full else own[n][1]):
                bad.append((path.parent.name, n))
            seen[n] = seen.get(n, 0) + 1
missing = [x for x in NAMES if tuple(x.split(".")) not in seen]
print(f"{pages} pages, {len(own)} declarations of Init compared, {len(seen)} of them occur, {len(bad)} differ {bad[:5]}")
print("asked for but in no page so far:", missing)
sys.exit(bool(bad))
