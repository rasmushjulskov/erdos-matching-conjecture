"""One real serialization test and optionally an uncredited live object sample."""

from pathlib import Path
import argparse
import tempfile
from budget import Turn
from bind import compare_group
from clean import PARTS, inventory
from prepare import require, lean_env, digest

TEMPLATE = """module
public import Init

namespace ReaderTest

public inductive Flag where
  | on
  | off

@[expose] public def count : Nat := 7
public theorem exampleProof : True := True.intro

end ReaderTest
"""


def components(root, m):
    path = root.joinpath(*m.split("."))
    parts = [str(path.with_suffix(s)) for s in PARTS if path.with_suffix(s).is_file()]
    require(bool(parts), "no object " + m)
    return parts


def controls(turn, temp):
    original = TEMPLATE
    cases = {
        "same": original.replace(
            "namespace ReaderTest", "/- line movement -/\n\nnamespace ReaderTest"
        ),
        "proof": original.replace(":= True.intro", ":= id True.intro"),
        "definition": original.replace(":= 7", ":= 8"),
        "type": original.replace("True := True.intro", "True ∧ True := ⟨True.intro,True.intro⟩"),
        "inductive": original.replace("  | off", "  | off\n  | third"),
    }
    bundled = {}
    for name, text in {"original": original, **cases}.items():
        work = temp / name
        work.mkdir()
        (work / "ReaderTest.lean").write_text(text)
        lean, env = lean_env(work)
        turn.run(
            [*lean, "-o", "ReaderTest.olean", "ReaderTest.lean"],
            work / "lean.log",
            cwd=work,
            env=env,
        )
        bundled[name] = components(work, "ReaderTest")
    for name in cases:
        req = [("ReaderTest", bundled["original"], bundled[name], [])]
        try:
            result, cost = compare_group(turn, temp, temp, req)
        except RuntimeError as err:
            require(
                name != "same" and "different declaration" in str(err),
                "unexpected failure " + str(err),
            )
            print(name, "rejected", str(err).splitlines()[-1], flush=True)
        else:
            require(name == "same", "missed change " + name)
            require(len(result["ReaderTest"]) == 3, "module part missing")
            print("comments accepted", result, cost, flush=True)


def sample(turn, temp, work, source, items):
    """For diagnosis only. A complete run accepts a module only via bind.py."""
    asked = []
    index = inventory(work)
    same = 0
    for m in items:
        old = components(work / "input/lib", m)
        new = components(source, m)
        left = [digest(Path(p)) for p in old]
        require(
            left == [index[m]["files"][s] for s in PARTS if s in index[m]["files"]], "old pin " + m
        )
        same += left == [digest(Path(p)) for p in new]
        asked.append((m, old, new, index[m]["imports"]))
    result, cost = compare_group(turn, temp, work / "input", asked)
    print("sample only", len(result), "modules", same, "identical byte groups", cost, flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("base", type=Path)
    parser.add_argument("--sample", type=Path)
    parser.add_argument("--modules", nargs="*")
    parser.add_argument("--skip-fixture", action="store_true")
    args = parser.parse_args()
    base = args.base.resolve()
    turn = Turn(base)
    with tempfile.TemporaryDirectory(dir=base, prefix="controls-") as root:
        temp = Path(root)
        if not args.skip_fixture:
            controls(turn, temp)
        if args.sample:
            require(args.modules, "list the modules in the sample")
            sample(turn, temp, base, args.sample.resolve(), args.modules)


if __name__ == "__main__":
    main()
