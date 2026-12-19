"""Rebuild the two untrusted certificate packages in an empty generated tree."""
from pathlib import Path
import hashlib, os, subprocess, sys
base = Path(__file__).resolve().parent
work = base/'work'
def dig(f):
    return hashlib.sha256(f.read_text('utf8').encode('utf8')).hexdigest()
def run(name,*args):
    subprocess.run([sys.executable, '-B', str(work/(name+'.py')), *args], cwd=base, check=True)
def verify():
    manifest=(base/'LEAN-SHA256').read_text('utf8').splitlines()
    assert len(manifest)==101
    for line in manifest:
        expected,name=line.split('  ',1)
        if dig(base/name)!=expected:
            raise RuntimeError('Lean source differs: '+name)
    print('All 101 Lean sources match the audited original after newline normalization.')
if __name__=='__main__':
    if sys.argv[1:]==['--check']:
        verify()
    elif sys.argv[1:]:
        raise SystemExit('Run without arguments to generate or with --check to verify.')
    else:
        for name in ('Middle','Wide'):
            if (base/'SunProof'/name).exists():
                raise SystemExit('Use a fresh copy or check existing files with --check.')
        for name,b,p in [('middle',36864,96),('wide',655360,564)]:
            run('make_lattice',str(work/(name+'.json')),str(b),str(p))
        run('make_entries')
        run('make_rows')
        verify()
