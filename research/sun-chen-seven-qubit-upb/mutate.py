#!/usr/bin/env python3
"""Black-box tests. Check clean success first, then require specific rejections."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess
import sys

paths = ['certificate.json','obstruction.json','rank.json','direction.json']

def run(args, expected=None):
    p = subprocess.run([sys.executable,'check.py',*args],capture_output=True,text=True)
    if expected is None:
        if p.returncode:
            raise RuntimeError(p.stderr)
    elif p.returncode!=1 or p.stderr.strip()!='REJECT '+expected:
        raise RuntimeError((p.returncode,p.stdout,p.stderr,expected))
    else:
        print('PASS  rejected:',expected)

def corrupt(idx, change, expected):
    data = json.loads(Path(paths[idx]).read_text())
    change(data)
    with TemporaryDirectory(dir='.') as sandbox:
        f = Path(sandbox)/'bad.json'
        f.write_text(json.dumps(data))
        test = paths.copy()
        test[idx] = str(f)
        run(test,expected)

run(paths)
corrupt(0, lambda d:d['weights']['1234'].__setitem__(5,1),'exhausted diagonal 1234')
corrupt(0, lambda d:d['weights'].pop('4567'),'cut coverage')
corrupt(0, lambda d:d['axes'][0].update({'4':[2,7]}),'coincident bases')
corrupt(1, lambda d:d['axes'][2].update({'2':[100000,3200]}),'small overlap')
corrupt(1, lambda d:d['cycles']['567'].__setitem__(3,1),'cycle labels')
corrupt(2, lambda d:d.update(split=[3,2,4]),'rank pivot')
corrupt(3, lambda d:d['246'][1].__setitem__(7,1),'failed span 246')
corrupt(3, lambda d:d['1'].__setitem__(1,[0,0]),'zero pairing 1')
# This replacement still works as a span witness at this point, but its
# augmented columns are dependent and cannot give our generic certificate.
corrupt(3, lambda d:d.update({'247':[1,[3898535,-36975171,-22307971,179602851,0,0,0,0]]}),
        'augmented rank 247')
