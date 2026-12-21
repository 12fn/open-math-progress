#!/usr/bin/env python3
"""Run the real entry points on good data and on damaged copies, one change per run."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import shutil
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
def run(which, folder, error=None):
    proc = subprocess.run([sys.executable,str(root/'check'/(which+'.py')),str(folder)],
                          cwd=root, capture_output=True, text=True)
    if error is None:
        if proc.returncode:
            raise RuntimeError(proc.stderr)
        print('accepted',which)
    elif proc.returncode==0 or 'ValueError: '+error not in proc.stderr:
        raise RuntimeError(f'expected rejection for {error}, got {proc.stdout} {proc.stderr}')
    else:
        print('rejected',error)

def mutate(name,edit,expected):
    with TemporaryDirectory(dir=root) as tmp:
        folder=Path(tmp)/'certificates'
        shutil.copytree(root/'certificates',folder)
        p=folder/name
        old=p.read_text()
        if p.suffix=='.json':
            d=json.loads(old)
            edit(d)
            new=json.dumps(d)
            checker='graph'
        else:
            new=edit(old)
            checker='ranks' if name in ('ranks.txt','two-runs.txt') else 'bounds'
        if new==old:
            raise RuntimeError('mutation had no effect')
        p.write_text(new)
        run(checker,folder,expected)

def shift(d):
    d['histogram'][7]+=1
    d['histogram'][8]-=1

def main():
    for c in ('graph','bounds','ranks'):
        run(c,root/'certificates')
    mutate('BBBCC.json',lambda d:d['edges'].__setitem__(0,[0,2]),'bad cell')
    mutate('BBBBB.json',lambda d:d['masks'].pop(),'incomplete or invalid set of maximal matchings')
    mutate('BBBCC.json',shift,'wrong size distribution')
    mutate('BBBBB.json',lambda d:d.update(total=812),'wrong total')
    mutate('matrices.txt',lambda s:'1'+s[1:],'wrong matrix entry')
    mutate('local.txt',lambda s:s.replace('729 12','729 13'),'incorrect local certificate')
    mutate('short.txt',lambda s:s.replace('813 BBBCC','813'),'incorrect short certificate')
    mutate('runner.txt',lambda s:s.replace('768','769'),'incorrect runner certificate')

    mutate('two-runs.txt',lambda s:s[:-4]+'0\n','incorrect two-run certificate')
    mutate('ranks.txt',lambda s:s.replace('813 BBBCC','813'),'incorrect rank certificate')

if __name__=='__main__':
    main()
