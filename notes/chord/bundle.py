"""Assemble a local proof packet from a restricted list of source paths."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[2]
PREFIX = 'finite-matching/'
DATE = (2026,12,20,0,0,0)


def source_packet(out):
    """Use the complete reviewed inventory and keep a Git-free copy of that tree."""
    inventory = ROOT / 'meta/sources.sha256'
    subprocess.run([sys.executable, '-B', '-S', str(ROOT/'scripts/leak_scan.py')],
                   cwd=ROOT, check=True)
    records = {name: h for h, name in
               (line.split('  ', 1) for line in inventory.read_text().splitlines())}
    assert len(records) == len(inventory.read_text().splitlines())
    records['meta/sources.sha256'] = sha256(inventory.read_bytes()).hexdigest()
    files = [(name, ROOT/name) for name in sorted(records)]
    packet(out/'finite-matching-sources.zip', files, None, records)


def packet(path,files,manifest,expected=None):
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
            digests[key] = sha256(data).hexdigest()
            if expected is not None:
                assert digests[key] == expected[key], key
            add(key,data,expected is not None and bool(f.stat().st_mode & 0o111))
        assert digests
        if manifest:
            add(manifest, ''.join(f'{v}  {k}\n' for k,v in digests.items()).encode(),False)
    with ZipFile(tmp) as z:
        assert len(z.namelist()) == len(digests)+int(bool(manifest))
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
        source_packet(opt.out)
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
