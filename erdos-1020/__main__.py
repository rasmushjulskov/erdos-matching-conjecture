"""Replay all integer checks in the two-deletion proof, including the cover."""

import argparse
import sys
import zipfile
from pathlib import Path


def run(root, exact):
    import verify

    assert verify.scalars.run()
    paths = sorted(
        (p for p in (root / "certificates").iterdir() if p.name.endswith(".cert")),
        key=lambda p: p.name,
    )
    specs = [verify.load(p)[0] for p in paths]
    verify.tile(specs)
    margins = []
    for path, spec in zip(paths, specs, strict=True):
        args, data = verify.load(path)
        assert args == spec
        v = verify.verify(args, data)
        print(path.name, "margin", str(v) if exact else "%.6g" % v, flush=True)
        margins.append(v)
    print(
        "Covered all three cases with %d rectangles, minimum margin %.6g"
        % (len(paths), min(margins))
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exact", action="store_true", help="print rational margins")
    args = parser.parse_args()
    base = Path(__file__).resolve().parent
    sys.path.insert(0, str(base / "code"))
    if base.is_dir():
        run(base, args.exact)
    else:
        with zipfile.ZipFile(base) as archive:
            run(zipfile.Path(archive), args.exact)
