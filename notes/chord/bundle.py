"""Assemble a local proof packet from a restricted list of source paths."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo
import json
import re


ROOT = Path(__file__).resolve().parents[2]
CHORD = ROOT/'notes/chord'
PREFIX = 'finite-matching/'
DATE = (2026,12,20,0,0,0)


def sources():
    for pattern in ('*.py','*.sh','*.md','*.pdf','*.txt','exact/*.py','exact/*.json',
                    'exact/*.sh','exact/*.txt','direct/*.py','paper/*.tex','paper/*.sh','paper/*.py'):
        yield from CHORD.glob(pattern)
    for folder,names in [
      ('tools','emc emc_exact.py emc_ilp.py test_emc.py build.sh src/ls_search.cpp'),
      ('notes/selector','gap.py clique.py entropy.py audit_gap.py audit_entropy.py '
                        'GAP.md CLIQUE.md ENTROPY.md REASSIGN.md'),
      ('notes/boundary','small.py tail.py audit.py FIRST.md MEASURE.md TAIL.md'),
      ('notes/slice-exchange','polys.py slice3.py tail3.py boxes3.py fixed3.py cert3.py '
                              'audit3.py placements3.py replay.sh THREE.md EXCHANGE.md'),
      ('notes/spectra','chord-full.txt chord-replayed.txt chord-integer-base.txt chord-all-rows.txt chord-placements.txt'),
      ('src/EMC','origin.json LICENSE'),
      ('','lean-toolchain LICENSE LICENSE-DATA THIRD-PARTY-NOTICES.md scripts/lean.sh scripts/lean_scan.py')]:
        for name in names.split():
            yield ROOT/folder/name
    induction = (CHORD/'induction.sh').read_text()
    vendored = re.search(r'for upstream in (.*?)\ndo', induction, re.S)[1]
    digests = json.loads((ROOT/'src/EMC/origin.json').read_text())['modules']
    for name in vendored.replace('\\',' ').split():
        assert name.isalnum()
        f = ROOT/'src/EMC'/(name+'.lean')
        assert digests['EMC.'+name] == sha256(f.read_bytes()).hexdigest()
        yield f
    modules = re.search(r'for mod in (.*?)\ndo', induction, re.S)[1]
    for name in modules.replace('\\',' ').split():
        assert name.isalnum()
        yield ROOT/'src/Erdos1020General'/(name+'.lean')


def packet(path,files,manifest):
    path.parent.mkdir(parents=True,exist_ok=True)
    digests = {}
    tmp = path.with_suffix('.tmp')
    with ZipFile(tmp,'w',compression=ZIP_DEFLATED,compresslevel=5) as z:
        def add(name,data,execute):
            info = ZipInfo(PREFIX+name,DATE)
            info.create_system = 3
            info.external_attr = (0o100755 if execute else 0o100644) << 16
            z.writestr(info,data,compress_type=ZIP_DEFLATED,compresslevel=5)
        for key,f in sorted(files):
            assert f.is_file() and not f.is_symlink() and f.resolve()==f
            assert key not in digests and '..' not in key and not key.startswith('/')
            data = f.read_bytes()
            assert len(data) < 10*1024*1024
            add(key,data,key.endswith('.sh') or key in ('tools/emc','scripts/lean_scan.py'))
            digests[key] = sha256(data).hexdigest()
        assert digests
        add(manifest, ''.join(f'{v}  {k}\n' for k,v in digests.items()).encode(),False)
    with ZipFile(tmp) as z:
        assert len(z.namelist()) == len(digests)+1
        for key,digest in digests.items():
            assert sha256(z.read(PREFIX+key)).hexdigest()==digest
    tmp.replace(path)
    print(path,len(digests),'files',path.stat().st_size,'bytes')


def main():
    parser = ArgumentParser()
    parser.add_argument('--out',type=Path,default=ROOT/'build/packet')
    parser.add_argument('--witnesses',type=Path)
    opt = parser.parse_args()
    if not opt.witnesses:
        files = [(str(f.relative_to(ROOT)),f) for f in sources()]
        files.append(('README.md',CHORD/'PACKET.md'))
        packet(opt.out/'finite-matching-sources.zip',files,'SOURCES.sha256')
        return
    root = opt.witnesses.resolve()
    files = []
    for group in ('four','bulk','star'):
        record = (root/(group+'-checked.log')).read_text().splitlines()[-1].split()
        assert record[:3]==['PASS','solver-free',group]
        data = list((root/group).glob('*/*.wtn'))
        assert len(data)==int(record[3])>0
        files.extend(('witnesses/'+str(f.relative_to(root)),f) for f in data)
    packet(opt.out/'finite-matching-witnesses.zip',files,'WITNESSES.sha256')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    main()
