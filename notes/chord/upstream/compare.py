"""Check the upstream conjecture type under the research toolchain."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory
import os
import shutil

# Exact bytes for formal-conjectures 9097e2f9 and Mathlib d13f23b7.
MATH = "Mathlib/Combinatorics/Hypergraph/Basic.lean"
MATH_HASH = "5d68c77656475010afd99d157953afeacd23b4a2ad93b861202600a4f63408d0"
UPSTREAM = {
    "FormalConjecturesForMathlib/Combinatorics/Hypergraph/Basic.lean":
        "b1719a6665154f31d14d7999cbe034ebf2942728d3b52b3f7f5b92cc20422e62",
    "FormalConjecturesForMathlib/Combinatorics/SetFamily/PropertyB.lean":
        "318833034fd920b3cef2f0e466621de34660c92ee7f593156011c21b6b342934",
    "FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean":
        "0823fba654c8fd849c821338e6624aefac6935a92836523dde9eb6524874949a",
    "FormalConjecturesUtil/Attributes/AMS.lean":
        "e5a6b4b0cd42e1ad11e84b75bd89f78a9797a98e5b23d8b956f13190b9078d96",
    "FormalConjecturesUtil/Attributes/Basic.lean":
        "fe9a644de777d613c47ee2016ba381ad96b2a84cab011a79df00eb86682c4c33",
    "FormalConjectures/ErdosProblems/1020.lean":
        "477ea4a01b6644e5927875c802603c8d18bbb6b0571790a03b8e3f3d0ef32957",
}
SHIM = """module

public import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite
public import FormalConjecturesUtil.Attributes.Basic
"""


def copy(root, name, dst, expected):
    data = (root/name).read_bytes()
    if sha256(data).hexdigest() != expected:
        raise ValueError(f"source mismatch for {name}")
    (dst/name).parent.mkdir(exist_ok=True, parents=True)
    (dst/name).write_bytes(data)
    print("SOURCE", expected, name)


def overlay(root, target):
    """Make a private import tree with a freshly compiled Hypergraph.Basic."""
    rel = Path(MATH).with_suffix("")
    for name in rel.parts[:-1]:
        a, b = root/name, target/name
        b.mkdir()
        root, target = a, b
        if not a.is_dir():
            continue
        for p in a.iterdir():
            if p.name == rel.parts[rel.parts.index(name)+1] or (
                name == "Hypergraph" and p.name.startswith("Basic.")):
                continue
            (b/p.name).symlink_to(p, target_is_directory=p.is_dir())


def main(fc, math, tmp):
    local = Path(os.environ["LEAN_BUILD_DIR"]).resolve()
    libs = [Path(p).resolve() for p in os.environ["MATHLIB_PATHS"].split(os.pathsep)]
    cached = next(p for p in libs if (p/"Mathlib/Init.olean").exists())
    src, dest = tmp/"src", tmp/"obj"
    dest.mkdir()
    copy(math or cached.parents[3], MATH, src, MATH_HASH)
    for name, h in UPSTREAM.items():
        copy(fc, name, src, h)
    (src/"FormalConjecturesUtil.lean").write_text(SHIM)
    shutil.copyfile(Path(__file__).with_name("Statement.lean"), src/"Statement.lean")
    overlay(cached, dest)
    os.environ["LEAN_PATH"] = os.pathsep.join(map(str, (dest, local, *libs)))
    lean = [os.environ["LEAN_BIN"], "-j1", "-M"+os.environ["LEAN_MEM_MB"], "-s131072", "-R", str(src)]
    print("TOOL", check_output(lean[:1]+["--version"], text=True).strip())
    print("SUBSTITUTE FormalConjecturesUtil imports Hypergraph.Finite and Attributes.Basic")
    for name in [MATH, *list(UPSTREAM)[:-1], "FormalConjecturesUtil.lean", list(UPSTREAM)[-1],
                 "Statement.lean"]:
        out = (dest/name).with_suffix(".olean")
        out.parent.mkdir(exist_ok=True, parents=True)
        run([*lean, "-o", out, name], cwd=src, check=True)
    run([os.environ["CHECKER_BIN"], "-v", "Statement"], cwd=src, check=True)
    print("PASS upstream type, three definitions and kernel replay of the conditional theorem")


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("formal_conjectures", type=Path)
    cli.add_argument("--mathlib", type=Path)
    args = cli.parse_args()
    with TemporaryDirectory(dir=Path.cwd()/"build", prefix="statement-") as work:
        main(args.formal_conjectures, args.mathlib, Path(work))
