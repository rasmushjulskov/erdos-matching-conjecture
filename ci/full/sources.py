"""Exact sources for one job: small files from Git, the others from the job's own archive."""
from __future__ import annotations

from pathlib import Path
import lzma
import re
import sys
import tarfile

from common import ROOT, digest, filehash, require, source_path

sys.path.insert(0, str(ROOT / "scripts"))
import lean_scan  # noqa: E402

# Words that the general scan refuses, read and accepted in exactly these files.
# "impossible" is a theorem name. OuterWire has scoped notation, TriDegrees one tactic macro.
ACCEPTED = {
    "Erdos1020General.LinkPriceFinish": ("b9b6bf65d57f3e94a85e8a67637195051320edd6caa75548e43ae5f9e00d9852", {"impossible"}),
    "Erdos1020General.LinkPriceSegment": ("339d62931597deb65b0ac916c2ccb9432352a481f63c3f2dfc1cc141724fd254", {"impossible"}),
    "Erdos1020General.NodeClose": ("a58b1062cb65c030049bdb7656a07e88432b320c9d99e50fa9c4e610b5667463", {"impossible"}),
    "Erdos1020General.NodeInterval": ("6a67f656be7f6d4d530e6603e26fcc1981179ed7df8b3293b4d51a9456756133", {"impossible"}),
    "Erdos1020General.OuterWire": ("b7dbee3010841eef46b723bf4d49a96c9eaa54be2b581e6f1caa5af8acd53b57", {"infixr", "infix"}),
    "Erdos1020General.PeakLastCheck": ("65a526a6a359b7b9857247085d38b4bd4b486f68cb7c39a10a2026684b8294ad", {"impossible"}),
    "Erdos1020General.PeakLastFinish": ("ac18e1bd001b4660fe1bd5759a7d0148a81bce23840a6339519b170e3a525ad7", {"impossible"}),
    "Erdos1020General.PeakRule": ("aa22cdab32e4c4408104b5571c8343c50f2982a6464bac49e10e24b3f073bf86", {"impossible"}),
    "Erdos1020General.PeakThreshold": ("10f7f944bd83b9ce128184fa4647d12ba17f3ff30d8fce80ea3f24baf1f0c456", {"impossible"}),
    "Erdos1020General.PocketShort": ("caf73971abe456ed58a29c7f04c16172d7f56b3eddd349f2c725e01166aef34c", {"impossible"}),
    "Erdos1020General.TriDegrees": ("4b9303337ebde98375aae77ad26a01f2f4e4471ab588c52967b3ab7c7c449a26", {"macro"}),
}


# Some attributes run code in every later Lean process that imports the module. Only these four are used.
ATTRIBUTE = re.compile(r"@\s*\[([^\]]*)\]|\battribute\s*\[([^\]]*)\]")
ATTRIBUTES = {"simp", "expose", "instance_reducible", "local instance"}
META_WORD = re.compile(r"\b(?:Elab|MetaM|TermElabM|TacticM|CoreM|CommandElabM|ImportM|IO|by_elab|init|Syntax|TSyntax|Environment)\b")
# Read: three build proof terms with Lean's meta language, and in two `init` is a variable.
META_FILES = {f"Erdos1020General.{m}" for m in ("CodeReflexive", "CodeScanProof", "CodeScanTable", "TwinColex", "TwinShift")}


def check_attributes(module, text):
    text = re.sub(r"\bset_option\s+\S+", "", lean_scan.masked(text))
    for hit in ATTRIBUTE.finditer(text):
        for one in (hit[1] or hit[2] or "").split(","):
            require(one.strip() in ATTRIBUTES, f"{module} uses the attribute {one.strip()!r}")
    require(module in META_FILES or not META_WORD.search(text), f"{module} uses Lean's meta language")


def scan(module, data):
    """The lexical scan of the repository. The kernel replay and the axiom walk are the real checks."""
    check_attributes(module, data.decode("utf-8"))
    name = "src/" + source_path(module).as_posix()
    if module not in ACCEPTED:
        lean_scan.check_source(name, data)
        return
    pin, words = ACCEPTED[module]
    require(digest(data) == pin, f"{module} changed after its words were reviewed")
    text = data.decode("utf-8")
    require("\x00" not in text and not lean_scan._BIDI_AND_INVISIBLE.search(text), f"hidden characters in {module}")
    found = {m[0] for m in lean_scan._FLAG.finditer(lean_scan.masked(text))}
    require(found <= words, f"{module} uses {sorted(found - words)}")


def unpack(archive, record, wanted):
    """Read exactly the wanted members. Paths, links, extra and missing members are refused."""
    require(archive.stat().st_size == record["bytes"] and filehash(archive) == record["sha256"],
            f"{archive.name} is not the pinned archive")
    names = {source_path(m.name).as_posix(): m for m in wanted}
    seen = set()
    with lzma.open(archive) as stream, tarfile.open(fileobj=stream, mode="r|") as tar:
        for member in tar:
            require(member.isreg() and member.name in names and member.name not in seen,
                    f"unexpected member {member.name!r} in {archive.name}")
            m = names[member.name]
            require(member.size == m.bytes, f"wrong length of {m.name}")
            seen.add(member.name)
            yield m, tar.extractfile(member).read()
    require(seen == set(names), f"{archive.name} lacks {len(names) - len(seen)} sources")


def from_git(module, root=ROOT):
    """v2 sources stay in src/. New ones are in proof/src/. No module may be in both."""
    found = [p for p in (root / "src" / source_path(module), root / "proof/src" / source_path(module)) if p.is_file()]
    require(len(found) == 1, f"{module} has {len(found)} files in Git")
    return found[0].read_bytes()


def collect(plan, job, folder, target, root=ROOT):
    """Write the verified sources of one job below `target`."""
    modules = plan.of(job)
    packed = [m for m in modules if m.place != "git"]
    pairs = [(m, from_git(m.name, root)) for m in modules if m.place == "git"]
    if packed:
        record = plan.archives[job]
        require(re.fullmatch(r"[a-z0-9.-]+", record["file"]), "invalid archive name")
        pairs = [*pairs, *unpack(Path(folder) / record["file"], record, packed)]
    for m, data in pairs:
        require(len(data) == m.bytes and digest(data) == m.sha256, f"source mismatch for {m.name}")
        scan(m.name, data)
        path = target / source_path(m.name)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    return modules
