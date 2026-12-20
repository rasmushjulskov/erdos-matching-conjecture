"""Offline inspection with selected validators from a pinned, local PalomarSubmission archive."""

import io
import json
from pathlib import Path
import re
import sys
import tarfile
import tempfile

from audit import ROOT, check_sources, read, require, sha
from judge import stage


REV = "c18d9ea8e9c24a9e334bc0e6c0900b241162ea92"
ARCHIVE = "39d18ab5c8289c21b229c7db97d8627a1c469b78990c55a9395796c950241e55"


def validators(work):
    data = read(ROOT / "build/PalomarSubmission.tgz")
    require(sha(data) == ARCHIVE, "Unexpected validator archive. Review any upstream change.")
    # Copy only regular Python modules and their data. No actions, entry points or setup commands.
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as archive:
        for member in archive:
            path = member.name.removeprefix(f"PalomarSubmission-{REV}/")
            if member.isfile() and re.fullmatch(r"scripts/\w+\.py|(?:taxonomies/)?[\w-]+\.json", path):
                dest = work / path
                dest.parent.mkdir(exist_ok=True)
                dest.write_bytes(archive.extractfile(member).read())
    sys.path.insert(0, str(work))
    from scripts import verify_submission
    return verify_submission


def inspect(work):
    verifier = validators(work)
    report = {"scope": "local source, configuration and draft metadata checks only", "revision": REV,
              "metadata_sha256": sha(read(ROOT / "formalization.yaml"))}
    for target in ("cases", "full"):
        project = work / target
        expected = stage(project, target == "full")
        info, issues = verifier.inspect_lean_sources(project)
        require(not issues, str(issues))
        actual = verifier.load_comparator_config(project / "comparator.json")
        require(actual == expected, "Palomar parsed a different configuration")
        challenge = read(project / (actual["challenge_module"] + ".lean"))
        report[target] = {
            "files_checked": info["files_checked"], "theorems": actual["theorem_names"],
            "solution_present": (project / (actual["solution_module"] + ".lean")).is_file(),
            "challenge_lines": len(challenge.splitlines()), "challenge_bytes": len(challenge),
            "toolchain": verifier.supported_toolchain((project / "lean-toolchain").read_text()),
            "manifest_packages": len(verifier.manifest_packages(project)),
        }
    blockers = []
    try:
        verifier.submission_contract.load_formalization_metadata(ROOT / "formalization.yaml")
    except verifier.FormalizationValidationError as error:
        blockers.extend(str(issue) for issue in error.issues)
    try:
        verifier.repository_license_file(ROOT)
    except verifier.LicenseValidationError as error:
        blockers.append(str(error))
    report["draft_blockers"] = blockers
    report["registry"] = "not submitted"
    print(json.dumps(report, indent=2))
    return 2 if blockers else 0


if __name__ == "__main__":
    check_sources()
    with tempfile.TemporaryDirectory(dir=ROOT / "build", prefix="validators-") as directory:
        sys.exit(inspect(Path(directory)))
