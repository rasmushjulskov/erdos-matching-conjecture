"""Expand compact numerical hints to ordinary Gram factors using the standard library.

The output of this program is untrusted. A strict sign check is required
for every piece, irrespective of how its factors were obtained.
"""
from argparse import ArgumentParser
from array import array
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import sys
from zipfile import ZipFile
from time import perf_counter

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "readback"))
from payload import data, key
from check import system, at_point, on_line, on_rectangle, Ring
from grams import weights
from limits import validate
from sumcheck import test


KEYS = ("x", "y", "b", "B", "bt", "Bt", "change")
DIGEST = "57271e1469cb249217e788bb526aa62dcb19bca3a518f24a9297bd32a97d7682"


def location(header):
    tag, kind, z, *rest = header.split()
    assert tag == "chord1"
    if kind == "point":
        k, r = map(int, rest)
        area = "four" if k <= 4 else "x" if k > 24 else "y" if r > 23 else "grid"
        return z, area, 1
    if kind == "rect":
        return z, "corner", 15
    axis, j = rest[:2]
    return z, "four" if axis == "y" and int(j) <= 4 else axis, 8


def addresses():
    headers = [h for _, _, _, h in data(None, None) if h.split()[2] != "high"]
    assert len(headers) == 6061
    result = {}
    for h in sorted(headers, key=location):
        z, index, scale = key(h)
        name = f"{z}/{index}"
        assert name not in result
        result[name] = (scale, h)
    return result


def read_block(buf, n, size):
    """High bytes of binary64 numbers, grouped by byte position."""
    assert 3 <= size <= 8 and n * size <= len(buf)
    u = bytearray(n * 8)
    for i in range(size):
        u[7-i::8] = buf[i*n:(i+1)*n]
    values = array("d")
    values.frombytes(u)
    if sys.byteorder != "little":
        values.byteswap()
    return values, buf[n*size:]


def directions(s, p, parameters, w):
    # Evaluate each hint for the displacement matrices at the given center.
    values = s.graph.evaluate(dict(zip(KEYS, parameters, strict=True)), float)
    width = p - 1
    M = [[0.] * width for _ in range(s.nrows)]
    for i, j, ptr in s.indices:
        a = values[ptr]
        if a:
            k = j * width
            row = M[i]
            for g in range(width):
                row[g] += a * w[k+g]
    return M


def expand(s, p, body):
    """Return a little-endian array of free weights and polynomial Gram factors."""
    if body[0] == 0:
        return body[1:]
    assert body[0] == 1
    csize, wsize = body[1], body[2]
    buf = memoryview(body)[3:]
    diag = sum(n or 1 for _, _, n in s.blocks)
    if p > 1:
        params, buf = read_block(buf, len(KEYS), 8)
        d, buf = read_block(buf, diag, csize)
        w, buf = read_block(buf, (p-1)*s.ncols, wsize)
        M = directions(s, p, params, w.tolist())
    vals, buf = read_block(buf, s.nrows, csize)
    assert not buf
    out = array("d")
    off = 0
    for _, i, n in s.blocks:
        if n < 2:
            l = vals[i]
            out.append(l)
            if p > 1:
                f = .5 * d[off] * l if n else 1.
                out.extend(f * u for u in M[i])
            off += 1
            continue
        columns = [[] for _ in range(n)]
        at = i
        for j in range(n):
            for k in range(j+1):
                l = vals[at]
                at += 1
                columns[k].append(l)
                out.append(l)
            out.extend([0.] * (n-j-1))
        if p > 1:
            sym = [[M[i + max(j,k)*(max(j,k)+1)//2 + min(j,k)]
                    for k in range(n)] for j in range(n)]
            for g in range(p-1):
                for j in range(n):
                    y = [r[g] for r in sym[j]]
                    f = .5 * d[off+j]
                    for k, col in enumerate(columns):
                        x = 0.
                        for u in col:
                            x += u*y[k]
                            k += 1
                        out.append(f*x)
        off += n
    assert off == diag
    if sys.byteorder != "little":
        out.byteswap()
    return out.tobytes()


def verify(h, raw):
    """Derive a rigorous margin independently of the untrusted center and all scales."""
    _, kind, _, *rest = h.split()
    z, a, _ = location(h)
    s, caps, C, V = system(z, a)
    ratio = Q(1)
    if kind == "point":
        R = Ring(1, 0)
        pars = {k: R(v) for k, v in at_point(*map(int, rest)).items()}
        d = 0
    elif kind == "rect":
        R = Ring(2, 6)
        pars = on_rectangle(R, *map(Q, rest[:4]))
        d = 4
    else:
        R, d = Ring(1, 10), 7
        axis, j, q, b, t = rest[:5]
        ratio = Q(t)
        pars = on_line(R, axis, int(j), Q(q), Q(b)*ratio)
    z = weights(s, raw, R.dim, d, ratio)
    values = s.graph.evaluate(pars, R)
    validate(s.model, values, C, V)
    return test(s, values, z, caps, R.dim, d, R.degree)


def digest(path):
    ans = sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            ans.update(chunk)
    return ans.hexdigest()


def run(args):
    addr = addresses()
    assert digest(args.archive) == args.sha256, "Unexpected compact archive digest"
    seen = Counter()
    minima, durations = {}, Counter()
    bad = []
    with ZipFile(args.archive) as f:
        assert len(f.namelist()) == len(addr) and set(f.namelist()) == set(addr)
        if args.action == "list":
            print("PASS compact inventory", len(addr))
            return
        for name, (scale, h) in addr.items():
            z, a, p = location(h)
            if args.sample and seen[z,a,p] and "medium 5/288 7/384 7/192 11/288" not in h:
                continue
            now = perf_counter()
            s = system(z, a)[0]
            raw = expand(s, p, f.read(name))
            assert len(raw) == 8*p*sum(max(1, n*n) for _, _, n in s.blocks)
            if args.action == "expand":
                dst = args.directory / name
                dst.parent.mkdir(exist_ok=True, parents=True)
                with dst.open("xb") as d:
                    d.write(bytes([scale]) + raw)
            else:
                value = verify(h, raw)
                if value <= 0:
                    bad.append(name)
                    print("FAIL", name, value, file=sys.stderr, flush=True)
                tag = a + "-" + z
                durations[tag] += perf_counter() - now
                entry = value, name.split("/")[1]
                if tag not in minima or entry < minima[tag]:
                    minima[tag] = entry
            seen[z,a,p] += 1
            if sum(seen.values()) % 100 == 0:
                print("progress", sum(seen.values()), z, a, file=sys.stderr, flush=True)
    if bad:
        raise ArithmeticError(("nonpositive margins", bad))
    assert sum(seen.values()) == (43 if args.sample else 6061)
    if minima:
        # Keep the unreduced positive denominator for comparison with the Lean run.
        for tag, (q, index) in sorted(minima.items()):
            a, z = tag.split("-")
            n = sum(seen[z, a, p] for p in (1, 8, 15))
            den = (16 if tag == "corner-low" else 1000) << 304
            num = q * den
            assert num.denominator == 1 and num > 0
            print("BEGIN", tag, n)
            print("PASS", tag, n, "minimum", f"{int(num)}/{den}", "lower",
                  f"{int(q*10**15)}e-15", index, f"{int(durations[tag]*1000)}ms")
        print("PASS", len(minima), "groups", sum(seen.values()), "strict signs")
    else:
        print("PASS compact", args.action, sum(seen.values()), "pieces", len(seen), "shapes")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    cli = ArgumentParser()
    cli.add_argument("action", choices=("list", "expand", "verify"))
    cli.add_argument("archive", type=Path)
    cli.add_argument("directory", nargs="?", type=Path)
    cli.add_argument("--sample", action="store_true")
    cli.add_argument("--sha256", default=DIGEST,
                     help="expected digest for a locally regenerated candidate")
    args = cli.parse_args()
    if (args.action == "expand") != (args.directory is not None):
        cli.error("Supply an output directory only for expand")
    run(args)
