"""Optional transport of raw sum-of-squares factors. No executable payloads.

CHORD_EXPORT names a local output directory. Each file has an ASCII header and
an array of little-endian binary64 hints. No claimed sign is stored.
"""
from fractions import Fraction as Q
from math import ceil, floor
import os
from pathlib import Path


TARGET = os.environ.get('CHORD_EXPORT')


def store(system, meta, factors):
    if not TARGET:
        return
    m = system.model
    name = m.interval if m.region=='star' else m.region
    key = [meta[0],name,*map(str,meta[1:])]
    directory = Path(TARGET)/name
    directory.mkdir(parents=True,exist_ok=True)
    file = directory/('-'.join(key).replace('/','_')+'.wtn')
    tmp = file.with_suffix('.tmp')
    with tmp.open('wb') as out:
        out.write(('chord1 '+' '.join(key)+'\n').encode('ascii'))
        for a in factors:
            out.write(a.astype('<f8',copy=False).tobytes(order='C'))
    tmp.replace(file)


def point(system,p,factors):
    if TARGET:
        k,r = 1+1/p['x'],1/p['y']
        assert isinstance(k,Q) and k.denominator==r.denominator==1
        store(system,('point',k,r),factors)


def line(system,seg,fraction,degree,order,factors):
    if not TARGET or not fraction:
        return
    m,h = seg.center,seg.radius
    if m>h*fraction and ceil(1/(m+h*fraction))>floor(1/(m-h*fraction)):
        return
    store(system,('line',seg.variable,seg.other,m,h,fraction,degree,order),factors)


def rectangle(system,box,degree,order,factors):
    store(system,('rect',box.x0,box.x1,box.y0,box.y1,degree,order),factors)
