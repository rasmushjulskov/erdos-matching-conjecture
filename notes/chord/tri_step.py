"""The seven moment regions at k=3. This uses the four-row system verbatim."""
from fractions import Fraction as Q
import sys
import time

from flint import ctx

from bands import cover
from fixed import Engine
from four_row import FourMarked
from grid import BULK, one
from lines import fit
from marked import BINS
from model import Chord
from star_grid import find
from star_lines import fit as marked_fit
from tri_scalar import point3, check


def run(names):
    begin = time.perf_counter()
    for name in names:
        assert name in BULK or name in BINS
        marked = name in BINS
        engine = Engine(FourMarked(name) if marked else Chord(name))
        fixed = find if marked else one
        method = marked_fit if marked else fit
        warm = None
        margins = []
        for r in range(3,24):
            warm,kind,gap = fixed(engine,point3(r),[warm])
            margins.append(gap)
            print('pass',3,r,name,kind,'%.9g'%gap,flush=True)
        n,t,gap = cover(engine,'y',3,24,7,name,method,fixed,lambda k,r:point3(r))
        assert min(margins)>0 and gap>0
        print('three',name,len(margins),n,t,'%.9g'%min(gap,*margins),
              round(time.perf_counter()-begin,2),flush=True)


if __name__ == '__main__':
    ctx.prec = 128
    check()
    run(list(BULK)+list(BINS) if sys.argv[1]=='all' else sys.argv[1].split(','))
