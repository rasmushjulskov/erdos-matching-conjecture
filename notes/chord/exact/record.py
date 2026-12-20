"""Pin every raw file and its domain in a small text record.

Reading this record verifies the membership and the domains of the cover.
The signs require the actual files and either arithmetic verifier.
"""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
RECORD = HERE / 'cover.txt'
MANIFEST = '1f2742a4bc36d98bdf9e04976c33b0b6ae1beef752a87458ce9df6e19cf02553'
NAMES = ('low','high','middle','far','small','medium','large')


def filename(header):
    tag,*keys = header.split()
    assert tag == 'chord1'
    return '-'.join(keys).replace('/','_') + '.wtn'


def snapshot(root):
    for group in ('bulk','four','star'):
        for file in sorted((root/group).glob('*/*.wtn')):
            body = file.read_bytes()
            header = body[:512].split(b'\n',1)[0].decode('ascii')
            assert file.name == filename(header) and file.parent.name == header.split()[2]
            yield f'{sha256(body).hexdigest()} {group} {header}\n'


def parse(lines):
    manifest = []
    data = {}
    for entry in lines:
        digest,group,header = entry.rstrip().split(' ',2)
        assert group in ('four','bulk','star') and len(digest)==64
        tag,kind,name,*args = header.split()
        assert name in NAMES and (group=='four' or (name in NAMES[:4])==(group=='bulk'))
        key = f'witnesses/{group}/{name}/{filename(header)}'
        manifest.append(f'{digest}  {key}\n')
        rows = data.setdefault((group,name),[])
        if kind == 'point':
            k,r = map(int,args)
            assert k>=4 and r>=3 and (k<=24 or r<=23)
            if k>24:
                piece = ('x',r,Q(1,k-1),Q(1,k-1))
            elif r>23:
                piece = ('y',k,Q(1,r),Q(1,r))
            else:
                piece = ('grid',k,r)
        elif kind == 'line':
            axis,other,a,h,s,_,_ = args
            assert axis in ('x','y')
            a,h,s = map(Q,(a,h,s))
            assert 0 < s <= 1 and h>0 and 0<=a-h and a+h<=Q(1,24)
            piece = (axis,int(other),a-h*s,a+h*s)
        else:
            assert kind=='rect'
            x0,x1,y0,y1,_,_ = args
            piece = ('rect',*map(Q,(x0,x1,y0,y1)))
        rows.append(piece)
    assert len(set(m.split('  ')[1] for m in manifest)) == len(manifest)
    assert sha256(''.join(sorted(manifest,key=lambda s:s.split('  ')[1])).encode()).hexdigest()==MANIFEST
    return data


def summary(data):
    total = 0
    for group in ('four','bulk','star'):
        counts = Counter(item[0] for (g,_),items in data.items() if g==group for item in items)
        row = tuple(counts[i] for i in ('grid','x','y','rect'))
        assert sum(row) == sum(counts.values())
        print(group, *row, sum(row))
        total += sum(row)
    print('total',total)
    return total


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    if len(sys.argv)==2:
        lines = list(snapshot(Path(sys.argv[1])))
        data = parse(lines)
        assert ''.join(lines) == RECORD.read_text()
        print('PASS every raw file and domain matches the review record')
    else:
        assert len(sys.argv)==1
        data = parse(RECORD.read_text().splitlines())
        print('PASS domain record matches the fixed witness manifest digest')
    summary(data)
