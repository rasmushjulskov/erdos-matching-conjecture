"""Record the executable, its actual Lean imports and the supplied archives."""
from hashlib import sha256
from pathlib import Path
from subprocess import check_output
import json
import os
import re
import sys


def digest(path):
    h = sha256()
    with path.open("rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def manifest(items):
    return sha256("".join(f"{h}  {n}\n" for n, h in sorted(items.items())).encode()).hexdigest()


def record(label, data):
    print(label, json.dumps(data, sort_keys=True, separators=(",", ":")))


def identity(archives):
    paths = [Path(p) for p in ("scripts/lean.sh", "scripts/lean_incremental.py",
             "lean-toolchain", "notes/chord/signs.sh", "notes/chord/compact.sh")]
    for folder, suffixes in [("readback", (".py", ".sh", ".lean")), ("exact", (".py", ".txt", ".json"))]:
        paths.extend(p for p in (Path("notes/chord")/folder).iterdir() if p.suffix in suffixes)
    files = {str(p): digest(p) for p in paths}
    s = Path("SOURCES.sha256")
    commit = None
    if s.exists():
        entries = {name: h for h, name in (line.split("  ", 1) for line in s.read_text().splitlines())}
        for name, h in entries.items():
            p = Path(name)
            if not p.resolve().is_relative_to(Path.cwd()) or digest(p) != h:
                raise ValueError(f"source manifest mismatch at {name}")
        if not files.items() <= entries.items():
            raise ValueError("unrecorded driver file")
        if Path("COMMIT").exists():
            commit = Path("COMMIT").read_text().strip()
    elif Path(".git").exists():
        head = check_output(["git", "rev-parse", "HEAD"], text=True).strip()
        paths = ["src", *files]
        if not check_output(["git", "status", "--porcelain", "--", *paths]):
            commit = head
    if commit is not None and not re.fullmatch("[a-f0-9]{40,64}", commit):
        raise ValueError("invalid commit")
    record("SOURCE", dict(commit=commit, manifest=digest(s) if s.exists() else None,
           driver=manifest(files), archives=[digest(Path(p)) for p in archives],
           checkSigns=files["notes/chord/readback/CheckSigns.lean"],
           fresh=os.environ.get("CHORD_FRESH", "0") == "1"))


def imports():
    lib = Path(os.environ["LEAN_BUILD_DIR"]).resolve()
    work = lib.parents[2]
    if lib != work/"build/lib/lean" or work == Path.cwd() or not (work/"src").is_dir():
        raise ValueError("expected the isolated checkpoint tree")
    if os.environ["LEAN_PATH"].split(os.pathsep)[0] != str(lib):
        raise ValueError("unexpected import path")
    files = {}
    for obj in lib.rglob("*.olean"):
        rel = Path("src") / obj.relative_to(lib).with_suffix(".lean")
        h = digest(work/rel)
        if digest(rel) != h:
            raise ValueError(f"snapshot mismatch at {rel}")
        files[str(rel)] = h
    names = ("DyadRoster DyadValues DyadTheorem DyadStatement DyadCorner DyadChain SymbolBundle "
             "SymbolCancel SymbolData SymbolIndex SymbolList SymbolOrder SymbolRoute "
             "SymbolSparse SymbolWeights SymbolWords").split()
    ids = {n: files[f"src/Erdos1020General/{n}.lean"] for n in names}
    version = check_output([os.environ["LEAN_BIN"], "--version"], text=True).strip()
    return dict(version=version, count=len(files), sources=manifest(files), modules=ids)


def finish(path):
    report = Path(path)
    with report.open("rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            sys.stdout.buffer.write(b)
    sys.stdout.buffer.flush()
    print("RECHECK", digest(report))


def unseal(text):
    if not text.startswith("SOURCE "):
        return text
    source, kernel, rest = text.split("\n", 2)
    if not kernel.startswith("KERNEL "):
        raise ValueError("missing import record")
    for line in (source, kernel):
        json.loads(line.split(" ", 1)[1])
    body, sep, h = rest.rpartition("RECHECK ")
    if not sep or sha256((source+"\n"+kernel+"\n"+body).encode()).hexdigest()+"\n" != h:
        raise ValueError("missing or inconsistent transcript digest")
    return body


if __name__ == "__main__":
    mode, *args = sys.argv[1:]
    if mode == "inputs":
        identity(args)
    elif mode == "kernel":
        record("KERNEL", imports())
    elif mode == "compare":
        current = imports()
        for path in args:
            text = Path(path).read_text()
            if unseal(text) == text or json.loads(text.splitlines()[1][7:]) != current:
                raise ValueError(f"mismatched Lean sources or version for {path}")
            print("PASS", current["count"], "matching Lean sources", current["sources"], path)
    elif mode == "finish":
        finish(*args)
    else:
        raise ValueError(mode)
