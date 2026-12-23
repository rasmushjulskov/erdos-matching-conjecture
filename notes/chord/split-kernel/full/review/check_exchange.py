"""Use the two initial archives to test the Linux report without contacting the server."""

import argparse
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

from exchange import check, digest, read, require


def controls(root):
    with TemporaryDirectory() as tmp:
        remote = Path(tmp)
        worker = remote / "workers/linux"
        (worker / "ready").mkdir(parents=True)
        assignment = root / "workers/linux/assignment.json"
        (worker / "assignment.json").write_bytes(assignment.read_bytes())
        first, second = read(assignment)["allocation"]["linux"][:2]
        for tag in [first, second]:
            (worker / (tag + ".zip")).symlink_to(root / "transfers" / (tag + ".zip"))
            path = Path("proof") / tag / "sealed.json"
            (worker / path).parent.mkdir(parents=True)
            (worker / path).write_bytes((root / path).read_bytes())
        mark = Path("ready") / (second + ".json")
        (worker / mark).write_bytes((root / "transfers" / mark).read_bytes())
        error = worker / "proof" / second / "0000.failure.json"
        error.write_bytes(b"synthetic error")
        other = check(remote, first=2)
        report = check(root, other, first=2)
        require(report["scope"] == "partial", "scope")
        require(
            report["linux_refusals"] == {str(error.relative_to(remote)): digest(error)},
            "missing remote refusal",
        )
        for field in ("archive", "seal", "ready", "pieces", "owners"):
            altered = deepcopy(other)
            altered["linux"][second][field] = None
            try:
                check(root, altered, first=2)
            except ValueError as exc:
                require(
                    "different Linux and Mac results" in str(exc), "unexpected error"
                )
            else:
                raise ValueError("accepted change to " + field)
        (worker / mark).write_bytes(
            (worker / mark).read_bytes().replace(b'"tag":"leaf-', b'"tag":"x-')
        )
        try:
            check(remote, first=2)
        except ValueError as exc:
            require("different worker record" in str(exc), "unexpected rejection")
        else:
            raise ValueError("accepted altered worker record")
    print(
        "Two local copies agreed. Reported simulated refusal and rejected six changes."
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    controls(parser.parse_args().base.resolve())
