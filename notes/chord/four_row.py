"""Use the general moment method at k=4, with weaker selector constants."""
from fractions import Fraction as Q
import sys
import time

from flint import ctx

from bands import cover
from fixed import Engine
from four_scalar import point4, scalar_checks
from grid import BULK, one
from lines import fit
from marked import BINS, Marked
from model import Chord
from star_grid import find
from star_lines import fit as marked_fit


class FourMarked(Marked):
    def __init__(self, name):
        super().__init__(name, exterior=Q(1,30))

    def minimum_mass(self):
        return Q(1,25)

    def operator_square(self):
        return self.x*self.x


def run(names):
    begin = time.perf_counter()
    for name in names:
        marked = name in BINS
        engine = Engine(FourMarked(name) if marked else Chord(name))
        fixed = find if marked else one
        method = marked_fit if marked else fit
        warm = None
        margins = []
        for r in range(3,24):
            warm,kind,gap = fixed(engine,point4(r),[warm])
            margins.append(gap)
            print('pass',4,r,name,kind,'%.9g'%gap)
        n,t,gap = cover(engine,'y',4,24,7,name,method,fixed,lambda k,r:point4(r))
        assert min(margins)>0 and gap>0
        print('four',name,len(margins),n,t,'%.9g'%min(gap,*margins),
              round(time.perf_counter()-begin,2))


if __name__ == '__main__':
    ctx.prec = 128
    scalar_checks()
    if len(sys.argv)>1:
        run(list(BULK)+list(BINS) if sys.argv[1]=='all' else sys.argv[1].split(','))
