"""Provide untrusted binary hints keyed by the exact reciprocal interval."""

from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import sys
from zipfile import ZipFile

EXACT = Path(__file__).resolve().parents[1] / "exact"
sys.path.insert(0, str(EXACT))
from record import RECORD, filename


def key(header):
    tag, kind, z, *args = header.split()
    assert tag == "chord1"
    if kind == "point":
        k, r = map(int, args)
        return z, f"p-{k-1}-{r}", 16
    if kind == "line":
        axis, p, a, h, ratio, d, g = args
        a, h, ratio = map(Q, (a, h, ratio))
        assert d == "7" and 16 % ratio.denominator == 0 and 0 < ratio <= 1
        other = int(p) - int(axis == "y")
        name, bounds = [axis, str(other)], (a - h * ratio, a + h * ratio)
        scale = int(16 * ratio)
    else:
        assert kind == "rect" and args[-2:] == ["4", "7"]
        name, bounds = ["c"], map(Q, args[:4])
        scale = 16
    for q in bounds:
        name.extend((str(q.numerator), str(q.denominator)))
    return z, "-".join(name), scale


def data(w, t):
    for line in RECORD.read_text().splitlines():
        digest, group, header = line.split(" ", 2)
        yield w, "witnesses/" + group, digest, header
    for line in (EXACT / "triples.txt").read_text().splitlines():
        digest, header = line.split(" ", 1)
        yield t, "triples", digest, header


def write(w, t, out, sample):
    count = defaultdict(int)
    paths = set()
    for archive, group, digest, header in data(w, t):
        _, kind, region, *_ = header.split()
        if region == "high":
            continue
        z, name, scale = key(header)
        path = out / z / name
        assert path not in paths
        paths.add(path)
        case = group, z, name[0]
        if sample and count[case] and "medium 5/288 7/384 7/192 11/288" not in header:
            continue
        body = archive.read(f"finite-matching/{group}/{z}/{filename(header)}")
        assert sha256(body).hexdigest() == digest
        h, raw = body.split(b"\n", 1)
        assert h.decode("ascii") == header
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(bytes([scale]) + raw)
        count[case] += 1
    assert len(paths) == 6061
    print("PASS", sum(count.values()), "binary hints for", len(paths), "unique domains")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    cli = ArgumentParser()
    cli.add_argument("witnesses", type=Path)
    cli.add_argument("triples", type=Path)
    cli.add_argument("dest", type=Path)
    cli.add_argument("--sample", action="store_true")
    args = cli.parse_args()
    with ZipFile(args.witnesses) as w, ZipFile(args.triples) as t:
        write(w, t, args.dest, args.sample)
