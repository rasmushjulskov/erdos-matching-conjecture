#!/usr/bin/env python3
"""Check coverage and source anchors. Mathematical correspondence needs review."""
import json
from pathlib import Path
import re
import runpy

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "notes/chord/paper"
PROOF = ROOT / "src/Erdos1020General"
NAMES = runpy.run_path(str(ROOT / "ci/verify-lean-core.py"))["HEADLINE_THEOREMS"]
LINK = re.compile(r"\[([^\]\n]+)\]\(([^)\n]+)\)")
ENTRY = re.compile(r"^### \[([^\]]+)\]\(([^)]+)\)\n<!-- ([\w:]+) -->$", re.M)
DECL = re.compile(r"^(?:noncomputable )?(theorem|lemma|def|structure|abbrev) ([\w.]+)")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def results():
    main = (PAPER / "main.tex").read_text()
    kinds = set(re.findall(r"\\newtheorem\{(\w+)\}", main)) - {"definition"}
    pattern = re.compile(r"\\begin\{(" + "|".join(sorted(kinds)) + r")\}(?:\[[^\]]+\])?\s*")
    index = {}
    for part in re.findall(r"\\input\{([^}]+)\}", main):
        src = PAPER / f"{part}.tex"
        text = src.read_text()
        for match in pattern.finditer(text):
            line = text.count("\n", 0, match.start()) + 1
            path = f"{src.relative_to(ROOT)}#L{line}"
            label = re.match(r"\\label\{([\w:]+)\}", text[match.end():])
            require(label and label[1] not in index, f"Missing or duplicate label at {path}")
            index[label[1]] = path
    for part in PAPER.glob("*.tex"):
        for ref in re.findall(r"\\code\{([^{}]+)\}", part.read_text()):
            name = ref.replace(r"\_", "_").split()[0]
            if not name.endswith((".lean", ".sh", ".py", ".md", ".txt", ".json", ".tex")):
                continue
            dirs = (ROOT, ROOT / "notes", PAPER.parent, PAPER.parent / "exact",
                    ROOT / "notes/spectra", ROOT / "notes/slice-exchange", PROOF)
            require(any((folder / name).is_file() for folder in dirs),
                    f"{part.name} refers to missing source {name}")
    return index


def check_links(doc):
    lean = 0
    for anchor, target in LINK.findall(doc.read_text()):
        if "://" in target or target.startswith("#"):
            continue
        rel, _, frag = target.partition("#")
        path = (doc.parent / rel).resolve()
        require(path.is_relative_to(ROOT) and path.is_file(), f"{doc.name}: bad link {target}")
        if not re.fullmatch(r"L\d+", frag):
            continue
        lines = path.read_text().splitlines()
        n = int(frag[1:])
        require(0 < n <= len(lines), f"Invalid line number in {target}")
        if path.suffix != ".lean" or not anchor.startswith("`"):
            continue
        lean += 1
        name = anchor.strip("`")
        found = DECL.match(lines[n-1])
        require(found and ("." + name).endswith("." + found[2]), f"{name} moved from {target}")
        if found[1] in ("lemma", "theorem") and path.parent == PROOF:
            full = name if name.startswith("Erdos1020.") else "Erdos1020." + name
            require((f"Erdos1020General.{path.stem}", full) in NAMES, f"Missing audit of {full}")
    return lean


def main():
    paper = results()
    doc = (ROOT / "THEOREMS.md").read_text()
    entries = ENTRY.findall(doc)
    require(len(entries) == len(paper) == 22, "Unexpected number of numbered results")
    require([(tag, ref) for _, ref, tag in entries] == list(paper.items()),
            "Concordance and paper declarations differ in order, labels or lines")
    report = (ROOT / "notes/spectra/chord-axioms.txt").read_text().splitlines()
    names = [name for _, name in NAMES]
    require([line.split("'")[1] for line in report[:-1]] == names, "Axiom report differs")
    core = json.loads((ROOT / "meta/lean-closure.json").read_bytes())
    require(report[-1].split()[:2] == ["ALL_PROJECT_DECLS_AUDITED", str(len(core["module_sha256"]))],
            "Wrong module count in axiom report")
    require(len(names) == len(set(names)), "Duplicate axiom audit names")
    guides = ["README.md", "VERIFYING.md", "THEOREMS.md", "REVIEW.md", "MAP.md",
              "notes/chord/PROOF.md", "notes/chord/PACKET.md", "notes/chord/REPLAY.md"]
    lean = sum(check_links(ROOT / path) for path in guides)
    print(f"PASS {len(entries)} numbered results, {lean} named Lean links, {len(names)} axiom reports")


if __name__ == "__main__":
    main()
