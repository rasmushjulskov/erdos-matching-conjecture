"""Check the numerical tables and cross-references in the TeX source."""
import ast
import json
from fractions import Fraction as Q
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
NOTES = HERE.parents[1]
sys.path.insert(0, str(HERE.parent))
from model import Chord
from marked import BINS


def source(stem):
    return (HERE / (stem + ".tex")).read_text(encoding="utf-8")


def rows(stem, label):
    body = source(stem).split(r"\label{tab:" + label + "}", 1)[1]
    body = body.split(r"\midrule", 1)[1].split(r"\bottomrule", 1)[0]
    return [[v.strip() for v in s.split("&")] for s in body.split(r"\\") if s.strip()]


def weights():
    root = ast.parse((NOTES / "slice-exchange" / "cert3.py").read_text())
    hints, = [ast.literal_eval(node.value) for node in root.body
              if isinstance(node, ast.Assign) and len(node.targets) == 1
              and getattr(node.targets[0], "id", None) == "HINT"]
    actual = []
    for row in rows("three", "weights"):
        assert len(row) == 6
        for offset in (0, 3):
            name, a, b = row[offset:offset+3]
            name = re.sub(r"[^a-zA-Z0-9.]", "", name).removeprefix("code")
            actual.append((name, int(a), int(b)))
    assert len(actual) == 22 and sorted(actual) == sorted(hints)
    raw = json.loads((HERE.parent / "exact" / "weights3.json").read_text())
    for name, a, b in actual:
        num, den = raw[name]
        assert len(den) == 1
        assert [1000*v for v in num] == [den[0]*a, 3*den[0]*b]
    print("PASS 22 affine three-row weights in both certificates")


def regions():
    # Compare as polynomials in the two star parameters using independent
    # rational substitutions. All endpoints in the table are affine.
    entries = rows("moment", "regions")
    names = [name for name, *_ in entries]
    assert names == ["low", "high", "middle", "far", "star"]
    for name, e, v in entries:
        model = Chord(name)
        for x, y, b, B in [(Q(1, 4), Q(1, 3), Q(2, 5), Q(5, 12)),
                           (Q(1, 50), Q(1, 42), Q(37, 100), Q(38, 100))]:
            data = model.graph.evaluate(dict(x=x, y=y, b=b, B=B, change=Q(1)))
            def get(val):
                return val if isinstance(val, Q) else data[val.i]

            def read(val):
                t = val.strip()
                if t.startswith("e_*"):
                    return get(model.estar) + Q(t[3:] or "0")
                if t.endswith("v_*"):
                    return get(model.vstar) * Q(t[:-3] or "1")
                return Q(t)

            for text, pair in ((e, model.er), (v, model.vr)):
                assert text.startswith(r"\([") and text.endswith(r"]\)")
                ts = text[3:-3].split(",")
                assert list(map(read, ts)) == list(map(get, pair)), (name, text)
    text = source("marked").split(r"Split the interval for \(\pi\) into ", 1)[1]
    parts = re.findall(r"\[([0-9.]+),([0-9.]+)\]", text.split("called", 1)[0])
    assert [(Q(l), Q(u)) for l, u in parts] == list(BINS.values())
    print("PASS five region rows and three subdivisions")


def counts():
    record = (NOTES / "spectra" / "chord-full.txt").read_text().splitlines()
    parsed = []
    for line in record:
        words = line.split()
        if words[0] == "grid":
            parsed.append([int(words[1]), 0, 0, 0])
        elif words[0] == "lines":
            assert words[5] == "pieces"
            parsed[-1][{"x": 1, "y": 2}[words[1]]] += int(words[6])
        elif words[0] == "surface":
            parsed[-1][3] += int(words[2])
    assert len(parsed) == 4
    assert parsed.pop() == [a+b for a,b in zip(parsed[1],parsed[2])]
    actual = [[int(v) for v in row[1:]] for row in rows("results", "counts")]
    assert actual == parsed
    total = sum(map(sum, actual))
    assert f"All {total:,} pieces have strict signs." in source("results")
    print("PASS three covering rows and", total, "pieces in the first transcript")
    sys.path.insert(0,str(HERE.parent/"exact"))
    from record import parse, RECORD
    data = parse(RECORD.read_text().splitlines())
    saved = []
    for group in ('four','bulk','star'):
        pieces = [t[0] for (g,_),items in data.items() if g==group for t in items]
        saved.append([pieces.count(key) for key in ('grid','x','y','rect')])
    actual[1][1] = saved[1][1]
    assert saved==actual
    assert f"It has {sum(map(sum,saved)):,} pieces." in source("results")
    assert f"column now has {saved[1][1]} pieces." in source("results")
    print("PASS",sum(map(sum,saved)),"archived domains and table correction")


def references():
    main = source("main")
    seen = set()

    def include(match):
        name = match[1]
        assert name not in seen
        seen.add(name)
        return re.sub(r"\\input\{([^}]+)\}", include, source(name))

    s = re.sub(r"\\input\{([^}]+)\}", include, main)
    assert seen | {"main"} == {f.stem for f in HERE.glob("*.tex")}
    labels = re.findall(r"\\label\{([^}]+)\}", s)
    assert len(labels) == len(set(labels))
    refs = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", s))
    assert refs <= set(labels), refs - set(labels)
    cites = set(re.findall(r"\\cite(?:\[[^\]]+\])?\{([^}]+)\}", s))
    assert cites == set(re.findall(r"\\bibitem\{([^}]+)\}", s))
    print("PASS", len(labels), "unique labels and", len(cites), "references")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    weights()
    regions()
    counts()
    references()
