"""A third page to measure receipt variants and one actual closing-tree leaf."""

import json
from pathlib import Path
import sys
import verify
from prepare import CLOSURE, NS, bank, digest, require, write
from bounded import DISPATCH, MOD, earlier, emit
from meter import run

MORE = [(1030, "Strip", "S41eb9d65b"), (908, "Rect", "Wc0f517c4e"), (4148, "Strip", "S9ed18a7dd")]
LEGACY = ("Dyad", "MediumK10R3")
LEAF = DISPATCH + "StampSlots4148.held"
ROOTS = [NS + s + ".sign" for _, _, s in MORE] + [LEAF, NS + LEGACY[1] + ".sign"]


def generate(work, assembly, inventory, fixed):
    idx = json.loads((work / "index.json").read_text())
    slots = bank(assembly, MORE, {k: e["source"] for k, e in idx.items()})
    write(work / "bridge-slots.json", slots)
    require(
        slots[-1]["module"] in idx[MOD + "StampSlots4148"]["imports"], "receipt missing from leaf"
    )
    mods = [p["module"] for p in slots] + [
        MOD + "StampSlots4148",
        MOD + "SignWitness" + "".join(LEGACY) + "Conclusion",
    ]
    emit(work, "bridges", mods, ROOTS, earlier(inventory, fixed))


def project(work, dest, sha, fixed, known):
    path = work / "bridges.ndjson"
    manifest = json.loads((work / "bridges.json").read_text())
    require(
        manifest["roots"] == ROOTS and manifest["closure"] == CLOSURE and manifest["sha256"] == sha,
        "bridge roots",
    )
    dest.mkdir(parents=True)
    ref, cost = verify.read_catalog(path, dest, "input", sha)
    thms = [k for k, v in ref.items() if v[0] == "thm"]
    # Untrusted partitions. Keep support theorems with their own table,
    # separate the legacy point, and put the final application last.
    labels = ["support", *[s for _, _, s in MORE], "StampSlots4148", "old-support", LEGACY[1]]
    groups = {k: [] for k in labels}
    boundary = thms.index(tuple(LEAF.split(".")))
    for j, k in enumerate(thms):
        if k in known:
            require(k in fixed, "unexpected duplicate bridge proof")
            continue
        n = verify.dotted(k)
        label = "support"
        for kind, s in [*((k, s) for _, k, s in MORE), LEGACY]:
            if NS + s + "." in n or "SignWitness" + kind + s in n:
                label = s
        if "StampSlots4148" in n:
            label = "StampSlots4148"
        if label == "support" and j > boundary:
            label = "old-support"
        groups[label].append(j)
    groups = {k: v for k, v in groups.items() if v}
    print("plan", [(k, len(v), v[0], v[-1]) for k, v in groups.items()], flush=True)
    plan = dest / "plan.json"
    write(plan, list(groups.values()))
    write(dest / "labels.json", list(groups.keys()))
    copies = dest / "always-full.json"
    write(copies, [i for i, n in enumerate(thms) if n in fixed])
    out = dest / "exports"
    projection = run(
        [verify.reader().with_name("project"), path, plan, out, copies], dest / "projection.log"
    )
    write(dest / "cost.json", dict(plan_read=cost, projection=projection))
    files = sorted(out.glob("part-*.ndjson"))
    require(len(files) == len(groups), "wrong count")
    return files


def preflight(work, stock, dest, sha, instance_pin):
    # This preflight cannot issue success for a proof. It catches bad schedules
    # before spending the time on a full replay.
    fixed = verify.read_instances(work / "instances.json", instance_pin)
    known = {tuple(k) for k in earlier(stock / "stock.catalog")}
    files = project(work, dest / "third", sha, fixed, known)
    stock_pin = json.loads((stock / "comparison.json").read_text())["sha256"]
    ref, _ = verify.read_catalog(stock / "stock.ndjson", dest, "known", stock_pin, piece=True)
    owners = {k: 0 for k, v in ref.items() if v[0] == "thm"}
    covered = set(ref)
    extra, _ = verify.read_catalog(work / "bridges.ndjson", dest, "bridge", sha, piece=True)
    verify.extend(ref, extra, fixed)
    for i, f in enumerate(files, 1):
        part, _ = verify.read_catalog(f, dest, str(i), digest(f), piece=True)
        own, imports, axs, allowed = verify.compare(
            ref, owners, part, fixed & part.keys() & owners.keys(), fixed
        )
        print("plan only", i, len(own), len(imports), len(axs), flush=True)
        owners.update({k: i for k in own})
        covered.update(part)
    verify.finish(ref, owners, covered)
    print("valid schedule only", verify.union_digest(ref), flush=True)


if __name__ == "__main__":
    mode, *args = sys.argv[1:]
    if mode == "export":
        generate(
            *(Path(x).resolve() for x in args[:-1]),
            verify.read_instances(Path(args[0]) / "instances.json", args[-1]),
        )
    elif mode == "preflight":
        preflight(*(Path(x).resolve() for x in args[:-2]), *args[-2:])
    else:
        raise SystemExit("export | preflight")
