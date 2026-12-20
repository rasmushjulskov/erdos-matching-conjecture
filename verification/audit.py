"""Small, fixed trust surface for the two local Erdős 1020 targets."""

import hashlib
import json
from pathlib import Path
import re
import subprocess
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parent
PINS = json.loads((ROOT / "pins.json").read_text())
AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
CASES = ["Erdos1020.erdos_1020_one", "Erdos1020.erdos_1020_boundary"]
FULL = "Erdos1020.erdos_1020"
LAKE = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
SNAPSHOT = "55d0167c53f49555c4a571b59086eab47324f02a"


class Failure(Exception):
    pass


def require(condition, message):
    # The checks must still run under python -O.
    if not condition:
        raise Failure(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read(path):
    require(path.is_file() and not path.is_symlink(), f"Expected a regular file at {path}")
    return path.read_bytes()


def unique(pairs):
    require(len(pairs) == len(dict(pairs)), "Repeated JSON key")
    return dict(pairs)


def config(full=False):
    base = ROOT / "full" if full else ROOT
    data = json.loads(read(base / "comparator.json"), object_pairs_hook=unique)
    expected = {
        "challenge_module": "FullChallenge" if full else "Challenge",
        "solution_module": "FullSolution" if full else "Solution",
        "theorem_names": [FULL] if full else CASES,
        "definition_names": [],
        "permitted_axioms": AXIOMS,
    }
    require(data == expected, f"Unexpected configuration in {base}/comparator.json")
    return data


def check_specializations():
    """Compare the two headers to substitutions in the pinned upstream theorem."""
    header = (ROOT / "full/statement.lean.in").read_text()
    one = header.replace("erdos_1020 ", "erdos_1020_one ").replace(
        "(n k : ℕ) (hk : 0 < k)", "(n : ℕ)")
    one = re.sub(r"\bk\b", "1", one)
    boundary = header.replace("erdos_1020 ", "erdos_1020_boundary ").replace(
        "(n k : ℕ)", "(k : ℕ)").replace("\n    (hrk : r * k - 1 ≤ n)", "")
    boundary = boundary.replace("(n - k", "(r * k - 1 - k")
    boundary = re.sub(r"\bn\b", "(r * k - 1)", boundary)
    cases = (ROOT / "statement.lean.in").read_text()
    actual = re.findall(r"^theorem .*? := by\n", cases, re.M | re.S)
    require(actual == [one, boundary], "The case headers diverge from the full statement")


def check_sources():
    frozen = {*LAKE, "MatchingSpec.lean", "statement.lean.in", "full/statement.lean.in",
              "licenses/Apache-2.0.txt"}
    require(set(PINS["sha256"]) == frozen, "Incomplete or unexpected list of pinned inputs")
    for name, digest in PINS["sha256"].items():
        require(sha(read(ROOT / name)) == digest, f"Pinned input changed: {name}")
    require(not (ROOT / "lakefile.lean").exists(), "Unexpected second Lake configuration")
    manifest = json.loads(read(ROOT / "lake-manifest.json"), object_pairs_hook=unique)
    packages = manifest["packages"]
    for package in packages:
        require(package["type"] == "git"
                and re.fullmatch(r"https://github.com/[\w.-]+/[\w.-]+", package["url"])
                and re.fullmatch("[0-9a-f]{40}", package["rev"]),
                f"Unpinned package {package['name']}")
    require([p["rev"] for p in packages if p["name"] == "mathlib"] == [PINS["mathlib"]],
            "Unexpected Mathlib revision")
    config()
    config(True)
    check_specializations()


def check_upstream():
    """Read pinned public bytes only. No upstream module is imported or compiled."""
    pin = PINS["upstream"]
    require(pin["repository"] == "google-deepmind/formal-conjectures"
            and re.fullmatch("[a-f0-9]{40}", pin["commit"]), "Invalid upstream pin")
    base = f"https://raw.githubusercontent.com/{pin['repository']}/{pin['commit']}"
    files = {}
    for path, digest in pin["sha256"].items():
        with urlopen(f"{base}/{path}", timeout=45) as response:
            data = response.read()
        require(sha(data) == digest, f"Upstream hash mismatch for {path}")
        files[Path(path).name] = data.decode()
    require(files["LICENSE"] == (ROOT / "licenses/Apache-2.0.txt").read_text(), "Licence drift")
    spec = (ROOT / "MatchingSpec.lean").read_text()
    for name, file in (("HasHypergraphMatching", "Finite.lean"),
                       ("extremalNumber", "Finite.lean"), ("f", "1020.lean")):
        pattern = rf"^(?:noncomputable )?def {name} .*?\n\n"
        source = re.findall(pattern, files[file], re.M | re.S)
        require(len(source) == 1 and source == re.findall(pattern, spec, re.M | re.S),
                f"Different definition of {name}")
    for source in (files["Finite.lean"], spec):
        require("namespace Finset\n\nvariable {V : Type*} [DecidableEq V]" in source
                and "namespace Hypergraph\n\nopen scoped Classical in" in source,
                "Unexpected definition context")
    header = (ROOT / "full/statement.lean.in").read_text()
    declarations = re.findall(r"^theorem erdos_1020 .*? := by\n", files["1020.lean"], re.M | re.S)
    require(declarations == [header], "Full statement differs from the upstream header")
    print(f"Matched all three definitions and the full theorem header at {pin['commit']}")


def check_snapshot():
    """Optional read-only cross-check against the *committed* private research tree."""
    blobs = {
        "src/Erdos1020General/Definitions.lean": "1846cfca4d81ccab4371af07c779d9780097d20d",
        "src/Erdos1020General/ChordStep.lean": "b5839adc123263758f871115e6e3c56dd0aa9810",
        "src/Erdos1020General/ChordCut.lean": "a69db303d99d067527706404aa2495368c9d29c0",
        "notes/chord/PROOF.md": "66485c00d1f5b6e28708a77f9bc6db430ee71063",
        "notes/chord/CHECK.md": "c30f40310c9f3e54ee17730ae974aec642099f6d",
        "notes/chord/REPLAY.md": "01083eb6dba9c59368bf4ca7ab527c7bd5dd66e5",
    }
    for path, expected in blobs.items():
        ref = f"{SNAPSHOT}:{path}"
        actual = subprocess.check_output(["git", "rev-parse", "--verify", ref], cwd=ROOT, text=True)
        require(actual.strip() == expected, f"Unexpected snapshot blob {ref}")
    print(f"Matched {len(blobs)} source and certificate references at {SNAPSHOT}")
    print("ChordExclusion.matching still takes ChordExclusion, ThreeExclusion and 2 ≤ k.")


def challenge(full):
    spec = (ROOT / "MatchingSpec.lean").read_text()
    path = ROOT / ("full/statement.lean.in" if full else "statement.lean.in")
    declarations = path.read_text().replace(":= by\n", ":= by\n  sorry\n")
    text = f"{spec}\nnamespace Erdos1020\n\n{declarations}\nend Erdos1020\n"
    require(text.count("  sorry\n") == len(config(full)["theorem_names"]),
            "Unexpected number of statement holes")
    require(len(text.encode()) <= 32 * 1024 and len(text.splitlines()) <= 300, "Large Challenge")
    return text


def check_proof(path):
    data = read(path)
    text = data.decode()
    require(re.match(r"\A(?:/-\n.*?-/\s*)?module\n", text, re.S) and len(text.splitlines()) <= 10000,
            f"Missing module header or too many lines in {path.name}")
    # Deliberately conservative for this small project, including tokens in comments.
    banned = (r"\b(?:sorry|sorryAx|admit|axiom|opaque|native_decide|include_str|unsafe|partial|"
              r"implemented_by|extern|csimp|trustCompiler|ofReduceBool|ofReduceNat|"
              r"Challenge|FullChallenge)\b|#eval|\brun_(?:cmd|meta)\b")
    match = re.search(banned, text)
    require(not match, f"Forbidden proof token in {path.name}: {match and match[0]}")
    return data
