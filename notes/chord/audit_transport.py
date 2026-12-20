"""Small end-to-end witness tests, including malformed inputs and coverage."""
from io import BytesIO
from pathlib import Path
from fractions import Fraction as Q
import os
import struct
import subprocess
import sys
import tempfile

from flint import ctx


def generate():
    from stars import engine
    from star_grid import find
    from search import point
    from four_row import FourMarked,point4
    from grid import limits,one
    from fixed import make,Engine
    from star_lines import fit as starfit
    from lines import fit
    from corner import Rectangle
    from segments import Segment
    from surface import trial
    from star_rectangles import trial as trial2
    ctx.prec=128
    one(make('high','core',limits=limits('high')),point(5,3),[])
    find(engine('small'),point(6,4),[])
    find(Engine(FourMarked('medium')),point4(3),[])
    assert fit(make('low','core',limits=limits('low')),
               Segment('x',7,Q(1,40),Q(1,250)),7)[0]
    assert starfit(engine('small'),Segment('x',7,Q(1,40),Q(1,250)),7,None)[0]
    assert starfit(engine('medium',exterior=Q(1,20)),
                   Segment('y',8,Q(1,512),Q(1,512)),7,None)[0]==1
    rect = Rectangle(Q(1,36),Q(1,35),Q(1,36),Q(1,35))
    for name in ['middle','low']:
        eng=make(name,'core','V' if name=='low' else '',limits=limits(name,True))
        assert trial(eng,rect,4,7,None)[0][0]<0
    eng=engine('large',narrow=True,exterior=Q(1,20))
    assert trial2(eng,rect,4,7,None)[0][0]<0


def reject(fn,*args):
    try:
        fn(*args)
    except (ValueError,AssertionError,ArithmeticError,StopIteration,RuntimeError):
        return
    raise ArithmeticError('tamper accepted')


def audit(root):
    from inventory import Cover
    from standalone import check
    ctx.prec=160
    paths=sorted(root.rglob('*.wtn'))
    assert len(paths)==9
    for p in paths:
        data=p.read_bytes()
        name,shape,gap=check(BytesIO(data))
        print('checked',name,*shape,'%.12g'%float(gap),flush=True)
        hdr,body=data.split(b'\n',1)
        if shape[0]=='grid':
            reject(check,BytesIO(hdr+b'\n'+bytes(len(body))))
            reject(check,BytesIO(data[:-8]))
            reject(check,BytesIO(data+bytes(8)))
            reject(check,BytesIO(hdr+b'\n'+struct.pack('<d',float('nan'))+body[8:]))
    cov=Cover()
    for r in range(3,24):
        cov.add(('grid',4,r),1)
    reject(cov.add,('grid',4,3),1)
    reject(cov.complete,'trial','four')
    cov.add(('y',4,24,30),1)
    cov.add(('y',4,32,None),1)
    reject(cov.complete,'trial','four')
    cov.add(('y',4,31,31),1)
    cov.complete('trial','four')
    cov.add(('y',4,24,None),1)
    reject(cov.complete,'trial','four')
    cov.boxes = [(0,Q(1,48),0,Q(1,24)),(Q(1,48),Q(1,24),0,Q(1,48))]
    reject(cov.rectangle_check)
    cov.boxes.append((Q(1,48),Q(1,24),Q(1,48),Q(1,24)))
    cov.rectangle_check()
    cov.boxes.append(cov.boxes[-1])
    reject(cov.rectangle_check)
    assert not {'numpy','scipy','clarabel'}.intersection(sys.modules)
    print('PASS nine checks, twelve payload rejections and six coverage rejections')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    if sys.argv[1:]==['generate']:
        generate()
    else:
        with tempfile.TemporaryDirectory() as name:
            subprocess.run([sys.executable,__file__,'generate'],check=True,
                           env={**os.environ,'CHORD_EXPORT':name})
            audit(Path(name))
