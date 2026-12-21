"""Pin the optional three-row covering and reconstruct its Lean strips."""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import sys

from domains import OUT, segments
from record import NAMES, filename

TRIPLES = Path(__file__).with_name('triples.txt')
DIGEST = '29873c3f8cb8942e2be530e9b80c991cf7b5bb8a8df7d090b54b6689d15c9195'


def read(root=None):
    rows = {name:([],[]) for name in NAMES}
    manifest, seen = [], set()
    for entry in TRIPLES.read_text().splitlines():
        digest, header = entry.split(' ',1)
        tag,kind,name,*args = header.split()
        assert name in NAMES and tag=='chord1'
        key = name+'/'+filename(header)
        assert key not in seen
        seen.add(key)
        manifest.append(f'{digest}  triples/{key}\n')
        if root is not None:
            b = (root/key).read_bytes()
            assert sha256(b).hexdigest()==digest
            assert b[:512].split(b'\n',1)[0].decode('ascii')==header
        grid, strips = rows[name]
        if kind=='point':
            k,r = map(int,args)
            assert k==3 and r>=3
            if r<24:
                grid.append(r)
            else:
                strips.append((Q(1,r),)*2)
        else:
            assert kind=='line'
            axis,k,a,h,z,d,n = args
            assert axis=='y' and k=='3'
            a,h,z = map(Q,(a,h,z))
            assert 0<z<=1 and h>0 and 0<=a-h and a+h<=Q(1,24)
            assert 0<=int(d)<int(n)<=20
            strips.append((a-h*z,a+h*z))
    assert sha256(''.join(manifest).encode()).hexdigest()==DIGEST
    if root is not None:
        assert {f.relative_to(root).as_posix() for f in root.glob('*/*.wtn')}==seen
    for grid, strips in rows.values():
        assert sorted(grid)==list(range(3,24))
        segments(strips)
    return rows


def module(rows):
    literal = '\n'.join(f'  | .{k} => {segments(b)}' for k,(_,b) in rows.items())
    nums = ' +\n    '.join(f'(tri .{k}).length' for k in rows)
    return f"""import Erdos1020General.CertAtlas

/-! The three-row analogue of the seven covers.
Generated from triples.txt by notes/chord/exact/tri_domains.py. -/

namespace Erdos1020.Domains

def tri : Region → List Segment
{literal}

set_option maxHeartbeats 800000 in
theorem tri_valid (z : Region) : valid 24 (tri z) = true := by
  cases z <;> decide +kernel

set_option maxHeartbeats 800000 in
theorem tri_size : 7 * 21 +
    {nums} = 488 := by decide +kernel

structure ThreeClaims (P : ℕ → Prop) (s : List Segment) : Prop where
  grid : ∀ r : ℕ, 3 ≤ r → r < 24 → P r
  line : ∀ t ∈ s, ∀ r : ℕ, t.holds r → P r

theorem tri_complete {{P : Region → ℕ → Prop}}
    (inputs : ∀ z, ThreeClaims (P z) (tri z)) (z : Region) (r : ℕ) (hr : 3 ≤ r) : P z r := by
  rcases Nat.lt_or_ge r 24 with h|h
  · exact (inputs z).grid r hr h
  obtain ⟨t,mem,contains⟩ := reaches (tri_valid z) h
  exact (inputs z).line t mem r contains

#print axioms tri_valid
#print axioms tri_size
#print axioms tri_complete
end Erdos1020.Domains
"""


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    write = '--write' in sys.argv[1:]
    args = [x for x in sys.argv[1:] if x!='--write']
    assert len(args)<=1
    data = read(Path(args[0]) if args else None)
    if args:
        print('PASS three-row file list, digests and raw headers')
    path = OUT/'TriAtlas.lean'
    src = module(data)
    if write:
        path.write_text(src)
    assert src==path.read_text()
    print('PASS three-row cover matches TriAtlas',*(len(s) for _,s in data.values()))
