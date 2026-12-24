"""Read a proposed receipt order strictly left to right with only the Python standard library.

No graph, no lookup of future theorem records and no pending placeholders.
This is a second composition check. The kernel executions and the authenticity
of the receipts remain prerequisites. Nothing here changes the run directory.
"""

import argparse
from collections import Counter
import gzip
from hashlib import sha256
import json
from pathlib import Path
import re
import sys


HERE = Path(__file__).resolve().parent
PLAN = "b99a769c7ddf3136d25b03acfc665e8e03f97b8e77ef73097f9fcb3b7356cd0e"
CENSUS = "9fae60672d000fe4515bd94ada22a43d29347f39a60c7ab1d682effa764a58c7"
SOURCES = "8d1fbf48629ab30705d750a46ac02fa8635b01f1898e8f306fc538450b1fb7e3"
INDEX = "d55fdbe9e8c766f840379cd8c787b77c9ea23b101ad088547905f7fcbc48a943"
INIT = "5f0a6e3177f93e3d8d0bdca2f639294a48b8b0b061afcb4d33a5706f2d09820c"
INSTANCES = "35204b9501e0807b359ecb73f727b6054e528f092b3733d55b5e38bc133ae880"
NAMES = "0e72ada5ccca45f8183bce132e4d1363e0cb7155c8dffc549f1132620d164429"
THEOREMS = "90ea217fe44cd589205f28f06d29a15572f82be0f40d51f542114af5ef33398e"
PROBLEM = "de5c9997e75635df1d2f101266af92405d82e02ce9f9172f3d115b9e57fbc2c2"
TARGET = "Erdos1020.Stamp.Dispatch.StampTheorem.erdos_1020"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
TOOLS = {
    # NanoDa binary -> (catalog reader, maximum permitted NanoDa MB)
    "cd46b91a3273d56e0c65e447e672a97f3fd9568c117ff6606d5602f1f14eaf91": (
        "fce768bef9884a5e20ac229bb47cbf06398c6cec9f8a57400c6866cf35d0abdf",
        12000,
    ),
    "5c34d6124b19dfd23c7d0377b520893cf8adec5c23fa0c809dde9e38eb201ffe": (
        "50aeb9ae55c9b12ee13664cd057def1e705fa9046c0ec2229facbcae49baa3d9",
        4000,
    ),
}
HEX = re.compile("[0-9a-f]{64}")
KINDS = {"def", "opaque", "inductive", "thm", "axiom", "quot"}


def expect(test, why):
    if not test:
        raise ValueError(why)


def packed(obj):
    return json.dumps(
        obj, ensure_ascii=False, sort_keys=True, separators=(",", ":"), allow_nan=False
    ).encode()


def pin(data):
    return sha256(data).hexdigest()


def read(path, digest=None):
    data = path.read_bytes()
    if digest is not None:
        expect(pin(data) == digest, f"changed file {path.name}")
    return json.loads(gzip.decompress(data) if path.suffix == ".gz" else data)


def target_type():
    def tagged(t, v):
        return pin(t.encode() + bytes([0]) + packed(v))

    def const_name(name):
        prefix = tagged("name", "anonymous")
        for bit in name.split("."):
            prefix = tagged("name", {"str": {"pre": prefix, "str": bit}})
        return prefix

    expression = tagged("expr", {"const": {"name": const_name("Erdos1020.Problem"), "us": []}})
    return tagged("interface", [const_name(TARGET), [], expression])


class Prefix:
    """Only entries from an earlier step may discharge a use or a recheck."""

    def __init__(self, initial, fixed):
        self.initial = initial
        self.fixed = fixed
        self.table = {}
        self.edges = 0
        self.counts = Counter()
        self.axioms = set()

    def step(self, ordinal, entries, permissions):
        here = set()
        deps = set()
        allowed = set()
        owners = []
        for parts, kind, sig, body, role in entries:
            expect(
                isinstance(parts, list)
                and parts
                and all(type(x) is str or type(x) is int and x >= 0 for x in parts),
                "malformed name",
            )
            n = packed(parts)
            expect(
                n not in here and kind in KINDS and HEX.fullmatch(sig) and HEX.fullmatch(body),
                "duplicate or malformed entry",
            )
            here.add(n)
            value = (sys.intern(kind), sig, body)
            if kind == "axiom":
                dotted = ".".join(map(str, parts))
                expect(dotted not in allowed, "ambiguous axiom spelling")
                allowed.add(dotted)
            if n in self.initial:
                expect(value == self.initial[n], "modified built-in declaration")
            elif kind in {"quot", "axiom"}:
                expect(kind == "axiom" and role == "use", "foreign axiom or primitive")
            if role in {"use", "repeat"}:
                expect(n in self.table, "forward or missing proof")
                earlier, provider = self.table[n]
                expect(earlier[0] == "thm" and provider < ordinal, "invalid provider")
                if role == "use":
                    expect(
                        kind == "axiom" and n not in self.fixed and sig == earlier[1],
                        "changed import or cut instance",
                    )
                else:
                    expect(n in self.fixed and value == earlier, "changed repeated proof")
                deps.add(provider)
            elif role == "own":
                expect(kind == "thm" and n not in self.table, "invalid or duplicate owner")
                self.table[n] = (value, ordinal)
                owners.append(n)
            else:
                expect(role == "full" and kind != "thm", "misclassified declaration")
                expect(self.table.setdefault(n, (value, None))[0] == value, "different definition")
                if kind == "axiom":
                    expect(dotted in AXIOMS, "unknown real axiom")
                    self.axioms.add(dotted)
            self.counts[role] += 1
        expect(owners and sorted(allowed) == permissions, "empty group or wrong axiom list")
        self.edges += len(deps)
        return owners

    def summary(self):
        names = sha256()
        thms = sha256()
        values = sha256()
        kinds = Counter()
        for name in sorted(self.table):
            info, _ = self.table[name]
            kind = info[0]
            kinds[kind] += 1
            names.update(kind.encode() + b" " + name + b"\n")
            if kind == "thm":
                thms.update(name + b"\n")
            values.update(b"[" + name + b"," + packed(info)[1:] + b"\n")
        expect(
            self.counts["own"] == kinds["thm"] and self.axioms == AXIOMS,
            "incomplete theorem or axiom coverage",
        )
        return dict(
            owners=self.counts["own"],
            imports=self.counts["use"],
            rechecks=self.counts["repeat"],
            declarations=len(self.table),
            kinds=dict(kinds),
            edges=self.edges,
            axioms=sorted(self.axioms),
            inventory=values.hexdigest(),
            declaration_names_sha256=names.hexdigest(),
            theorem_names_sha256=thms.hexdigest(),
        )

    def target(self):
        problem = self.table[packed(["Erdos1020", "Problem"])][0]
        goal = self.table[packed(TARGET.split("."))][0]
        expect(problem[0] == "def" and problem[2] == PROBLEM, "wrong statement definition")
        expect(goal[:2] == ("thm", target_type()), "wrong conclusion")


def load_order(base, library):
    """The five library pages are an independently checkable test prefix."""
    placements = (HERE / "placements.tsv").read_bytes()
    expect(pin(placements) == CENSUS, "changed ownership census")
    wanted = {
        name: (int(n), h) for name, n, h in (s.split() for s in placements.decode().splitlines())
    }
    expect(
        len(wanted) == 424 and sum(v[0] for v in wanted.values()) == 1461389, "incomplete census"
    )
    if library:
        wanted = {n: v for n, v in wanted.items() if n.startswith("library-")}
    pieces = {}
    pages = {}
    for tag in wanted:
        root = base / "proof" / tag
        seal = read(root / "sealed.json")
        current = read(root / "current.json")
        expect(
            seal["page"] == tag
            and seal["plan"] == PLAN
            and seal["owners"] == wanted[tag][0]
            and seal["receipts"] == pin(packed(current))
            and len(current) == seal["pieces"],
            "wrong seal " + tag,
        )
        pages[tag] = pin(packed(seal))
        for piece, h in current.items():
            expect(re.fullmatch(r"[0-9]{4,}[LR]*", piece), "invalid address")
            pieces[tag + "/" + piece] = (
                tag,
                piece,
                root / (piece + ".json.gz"),
                h,
                seal["binding"],
            )
    if library:
        return sorted(pieces), pieces, wanted, {}
    stats = read(base / "composed.json")
    order = read(base / "order.json.gz")
    expect(
        stats["status"] == "COMPOSED"
        and stats["missing"] == 0
        and stats["plan"] == PLAN
        and stats["sources"] == SOURCES
        and stats["target"] == TARGET
        and stats["modules"] == 11179
        and stats["pages"] == len(pages)
        and stats["clean"] == pin(packed(read(base / "binding/complete.json"))),
        "missing final binding",
    )
    expect(
        pages == read(base / "pages.json.gz") and stats["admitted"] == pin(packed(pages)),
        "changed page set",
    )
    expect(
        len(order) == len(pieces) == stats["pieces"]
        and set(order) == pieces.keys()
        and stats["ordered"] == pin(packed(order)),
        "missing, repeated or altered piece",
    )
    return order, pieces, wanted, stats


def check(base, library):
    raw = (HERE / "init-catalog.jsonl").read_bytes()
    expect(pin(raw) == INIT, "wrong initial declarations")
    initial = {packed(n): tuple(data) for n, *data in map(json.loads, raw.splitlines())}
    fixed = set(map(packed, read(base / "input/instances.json", INSTANCES)))
    order, pieces, census, claimed = load_order(base, library)
    ledger = Prefix(initial, fixed)
    total_cpu = 0
    size = 0
    peak = (0, "")
    buckets = {}
    for i, label in enumerate(order):
        tag, piece, path, h, binding = pieces[label]
        r = read(path, h)
        expect(
            r["format"] == "emc.kernel.1"
            and (r["page"], r["piece"]) == (tag, piece)
            and r["scope"] == NAMES
            and r["source_index"] == INDEX
            and r["final_sources"] == SOURCES
            and r["instance_policy"] == INSTANCES
            and r["binding"] == binding,
            "foreign receipt " + label,
        )
        tool = r["tools"]
        catalog, limit = TOOLS[tool["nanoda"]]
        expect(
            tool["version"] == "nanoda_bin 0.4.31" and tool["catalog"] == catalog,
            "wrong kernel tools",
        )
        kernel = r["nanoda"]
        rss = max(kernel["rss_mb"], kernel["footprint_mb"])
        expect(
            kernel["exit"] == r["read"]["exit"] == 0
            and 0 < rss <= limit
            and r["bytes"] > 0
            and HEX.fullmatch(r["sha256"])
            and HEX.fullmatch(r["log_sha256"]),
            "missing successful run",
        )
        total_cpu += kernel["cpu"]
        size += r["bytes"]
        peak = max(peak, (rss, label))
        prior = ledger.counts.copy()
        try:
            owned = ledger.step(i, r["entries"], r["policy"])
        except ValueError as exc:
            raise ValueError(f"{label} failed at position {i} with {exc}") from exc
        change = ledger.counts - prior
        expect(
            change["use"] == r["imports"]
            and change["repeat"] == r["rechecks"]
            and len(r["entries"]) == r["declared"]
            and len(owned) == r["owners"],
            "wrong entry totals",
        )
        expect(
            pin(packed(sorted(n.decode() for n in owned))) == r["owner_digest"],
            "changed piece ownership",
        )
        bucket = buckets.setdefault(tag, [])
        bucket.extend(owned)
        count, expected = census[tag]
        expect(len(bucket) <= count, "too many page owners")
        if len(bucket) == count:
            expect(
                pin(b"".join(n + b"\n" for n in sorted(bucket))) == expected, "wrong page owners"
            )
            del buckets[tag]
        if (i + 1) % 500 == 0:
            print("accepted in order", i + 1, "pieces", ledger.counts["own"], "owners", flush=True)
    expect(not buckets, "incomplete pages")
    result = ledger.summary()
    if library:
        expect(len(census) == 5 and result["owners"] == 18323, "library test coverage")
        status = "LIBRARY TEST ONLY"
    else:
        expect(
            result["declaration_names_sha256"] == NAMES
            and result["theorem_names_sha256"] == THEOREMS
            and result["owners"] == 1461389
            and result["declarations"] == 1652912,
            "wrong scope",
        )
        ledger.target()
        expect(claimed["signature"] == target_type(), "target type digest")
        for field, v in result.items():
            expect(v == claimed[field], "disagreement on " + field)
        status = "ORDER VERIFIED"
    return dict(
        result,
        status=status,
        pieces=len(order),
        pages=len(census),
        kernel_cpu_s=round(total_cpu, 3),
        peak_mb=peak[0],
        peak_piece=peak[1],
        export_bytes=size,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument(
        "--libraries", action="store_true", help="test the five library pages without a final claim"
    )
    args = parser.parse_args()
    print(json.dumps(check(args.base, args.libraries), indent=2, sort_keys=True))
