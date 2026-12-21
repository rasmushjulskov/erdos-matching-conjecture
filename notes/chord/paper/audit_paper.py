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


def tri_counts():
    from tri_domains import read, module, OUT
    data = read()
    assert module(data)==(OUT/'TriAtlas.lean').read_text()
    actual = [(k,len(g),len(s)) for k,(g,s) in data.items()]
    record = (NOTES/'spectra'/'chord-tri.txt').read_text().splitlines()
    for prefix in ('three ', 'checked flint ', 'checked integer '):
        checked = []
        for line in record:
            if line.startswith(prefix):
                name,n,m,*rest = line[len(prefix):].split()
                checked.append((name,int(n),int(m)))
                if prefix.startswith('checked'):
                    assert rest[:-1]==['margin','x','10^15'] and int(rest[-1])>0
        assert checked==actual
    total = sum(g+s for _,g,s in actual)
    assert f'All {total} pieces have strict signs.' in source('tristep')
    assert ','.join(str(s) for _,_,s in actual) in source('tristep')
    print('PASS',total,'three-row domains, two arithmetic readers and Lean strips')


def roster():
    from collections import Counter
    import logcheck
    import minimal
    from payload import data
    from record import RECORD
    records = (RECORD, HERE.parent / "exact/triples.txt")
    counts = [len(f.read_text().splitlines()) for f in records]
    high = Counter(group == "triples" for _,group,_,h in data(None,None) if h.split()[2]=="high")
    assert counts == [6383,488] and (high[False],high[True]) == (781,29)
    spec = NOTES / "spectra"
    groups = logcheck.inventory()
    count = logcheck.verify_list((spec/"chord-roster.txt").read_text(),groups)
    assert count == sum(counts)-sum(high.values()) == 6061
    margin, group, name = logcheck.verify((spec/"chord-groups.txt").read_text(),groups)
    assert (group,name) == ("corner-medium","c-5-288-7-384-7-192-11-288")
    assert int(10**15 * margin) == 1033133
    report = source("verification")
    assert "(6383-781)+(488-29)=6061" in report
    assert "1{,}033{,}133" in report and "340,634,155 bytes" in report
    assert "6,061" in source("main") and "not been independently reviewed" in source("main")
    far = minimal.headers()["far"]
    covered = set()
    for key, ((m,_),(r,top),keep) in far.items():
        assert keep
        if m >= 8 or (m in {4,5,6,7} and top is not None and top <= {4:6,5:8,6:15,7:48}[m]):
            covered.add(key)
    assert len(covered) == 758 and {f"p-{m}-3" for m in (4,5,6)} <= covered
    assert "758 entries" in source("sections") and "is 755" in source("sections")
    print("PASS 6061 roster keys, 30 grouped margins, 758 far cases including 3 overlaps")


def pencil():
    from pencil import TABLE, DEN
    seq = rows("pencil", "pencil")
    assert len(seq) == 8 and all(len(r) == 10 for r in seq)
    actual = [[int(q or 0) for q in r[h+1:h+5]] for h in (0,5) for r in seq]
    assert tuple(zip(*actual)) == TABLE and DEN == 2000
    assert sum(bool(q) for r in seq for h in (0,5) for q in r[h+1:h+5]) == 60
    assert 'All 19,734 lower bounds' in source('pencil')
    print('PASS 60 integers for the first projection bound')


def sections():
    import sectiontests
    tex = source("sections")
    lean = NOTES.parent / "src/Erdos1020General"
    assert r"\text{largest rank}&6&8&15&48&\text{unbounded}" in tex
    printed = {}
    for line in tex.split(r"\paragraph{Reproducing the signs.}")[1].splitlines():
        if not re.match(r"^(?:[\d,]+|\\ge16)&",line):
            continue
        row, w, g, t = line.removesuffix(r"\\").split("&")
        for i in row.removeprefix(r"\ge").split(","):
            assert int(i) not in printed
            printed[int(i)] = Q(w)*100, Q(g)*1000000, Q(t)*1000
    assert sorted(printed) == list(range(4,17))
    hint = r"⟨(\d+),(\d+),(\d+),(\d+),(\d+)⟩"
    total = 0
    for m, (rank,*triple) in sectiontests.ROWS.items():
        assert printed[m] == tuple(triple)
        assert rank == {4:6,5:8,6:15,7:48}.get(m,0)
        code = (lean / f"SectionCells{m:02}.lean").read_text()
        assert f"theorem row{m} : Covers {m} 3 {rank} :=" in code
        cases = re.findall(hint,code)
        assert cases and all(tuple(map(int, h[:3])) == printed[m] for h in cases)
        total += len(cases)
    assert total == 587 and "587 intervals" in tex
    constant, = re.findall(hint, (lean / "SectionWide.lean").read_text())
    assert tuple(map(int,constant)) == (*printed[16],25000,165000)
    assert r"d_0=.025,\ p_0=.165" in tex
    print("PASS far comparison",total,"rank intervals and one uniform set of constants")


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
    tri_counts()
    sys.path.insert(0,str(HERE.parent/"readback"))
    roster()
    pencil()
    sections()
    references()
