"""Compare every emitted certificate row with one built from literal sets."""
from fractions import Fraction
from math import prod
from pathlib import Path
import sys

from sample import FEATURES, Q, Sample, Rows
from unmarked import Plain
from marked_rows import MarkedRows
from pointwise import Site

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'exact'))
from check import system


class Check(Plain,MarkedRows,Site,Rows):
    def build(self):
        self.plain()
        if self.interval:
            self.marked()
        return self.emitted()


def convert(x):
    assert isinstance(x,(int,Fraction))
    return Q(x.numerator,x.denominator)


def compiled(s,region,area):
    obj,caps,_,_ = system(region,area)
    m = obj.model
    assert m.features==FEATURES
    scalar = obj.graph.evaluate(s.par,convert)
    symbols = [s.unknown(k) for k in m.symbols]
    cols = [prod((symbols[i] for i in mon),start=Q(1)) for mon in obj.monoms]
    values = [Q(0)]*obj.nrows
    for i,j,k in obj.indices:
        values[i] += scalar[k]*cols[j]
    return obj,values,caps,scalar


def inspect(region,expected,obj,rows,caps,scalar):
    absolutes = {}
    for i,j,k in obj.indices:
        if not scalar[k]:
            continue
        target = absolutes.setdefault(i,{})
        target[j] = target.get(j,0)+scalar[k]
    offset = 0
    pos = 0
    num_boxes = 0
    for tag,i,n in obj.blocks:
        assert i==offset
        if tag=='absolute':
            assert n==1 and len(absolutes[i])==2
            j, = set(absolutes[i])-{0}
            assert absolutes[i][0]==caps[j] and abs(absolutes[i][j])==1
            offset+=1
            num_boxes+=1
            continue
        key,d,values = expected[pos]
        pos+=1
        assert (tag,n)==(key,d), (pos,tag,n,key,d)
        for t,val in enumerate(values):
            assert not isinstance(val,float)
            real = rows[offset]
            if real!=val:
                raise ArithmeticError((region,tag,i,n,t,real,val,real-val))
            offset += 1
    assert offset==len(rows)==obj.nrows and pos==len(expected)
    return offset,num_boxes


def tamper(region,expected,obj,rows,caps,scalar):
    def reject(expected=expected,rows=rows,caps=caps):
        try:
            inspect(region,expected,obj,rows,caps,scalar)
        except (AssertionError,ArithmeticError):
            return
        raise ArithmeticError('tampered system was accepted')

    reject(expected=expected[1:])
    for key in ['insertion','joint upper','boundary True','selector','trace 1h','link sharp']:
        start = next(i for tag,i,n in obj.blocks if tag==key)
        broken = rows[:]
        broken[start] += Q(1,2**200)
        reject(rows=broken)
    reject(caps=[v+1 for v in caps])
    print('PASS reject one dropped block, six small perturbations and edited bounds')


def compare(s,region,area,stress=False):
    expected = Check(s,region,area).build()
    data = compiled(s,region,area)
    size,boxes = inspect(region,expected,*data)
    if stress:
        tamper(region,expected,*data)
    print('match',s.k,s.r,area,region,'rows',size,'including absolute bounds',boxes,flush=True)
    return size


def run(k,r,star,names,extra=False):
    s = Sample(k,r,star)
    print('family',k,r,'star' if star else 'fractional','distinct',len(set(s.c)),
          'exterior',s.u0,s.u1,'single-failure',s.t0,s.t1,'R',s.selector_mean,flush=True)
    areas = ['four'] if k in (3,4) else (['grid','x','y','corner'] if extra else ['grid'])
    total = sum(compare(s,name,area,extra and area=='grid' and name=='medium')
                for area in areas for name in names)
    for f in [s.value,s.moment,s.feature,s.powers,s.absence,s.site,s.exterior_accept]:
        f.cache_clear()
    return total


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    if len(sys.argv)>1:
        k,r,star,*names = sys.argv[1:]
        run(int(k),int(r),bool(int(star)),names)
    else:
        regions = ['low','high','middle','far','small','medium','large']
        n = sum(run(k,r,star,regions,extra=k==5 and not star) for k,r in [(4,3),(5,3),(4,4)]
                for star in (True,False))
        print('PASS all emitted entries against literal expectations',n)

