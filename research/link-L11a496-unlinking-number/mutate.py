#!/usr/bin/env python3
"""Run the independent checker as a black box with good and damaged inputs."""
import copy
import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

cases = [
    ('name', 'L11a495{0,0}'),
    ('pd.0', [6,2,7,1]),
    ('components.0', [1,2,4,3]),
    ('positive.0', 1),
    ('white.0', [6,3,13,1]),
    ('black.0', [1,14,7]),
    ('gram.0.2', 2),
    ('leading_minors.2', 81),
    ('signature', 4),
    ('nullity', 1),
    ('mixed.0.0', 1),
    ('under_rows', [1,2,8,9]),
    ('word', [-1,1,2,-2]),
    ('mu_abs', 0),
    ('pairs', 2),
    ('dimension', 8),
    ('counts.0', 15),
    ('counts.3', 1),
    ('switch', [1,2,3,3]),
    ('switch', [1,2,3,7]),
    ('faces.0', [2,-6]),
    ('faces.3', [-9,-11,-19]),
    ('faces.4', [9]),
    ('faces.5', [-11,-21]),
    ('circles', 2),
    ('value', 3),
]

def run(path):
    return subprocess.run([sys.executable,'-B','check.py',str(path)],
                          capture_output=True, text=True, timeout=10)

def main():
    original = Path('certificate.json')
    if run(original).returncode!=0:
        sys.exit('original failed')
    cert = json.loads(original.read_text())
    if set(cert)!={path.split('.')[0] for path,_ in cases}:
        sys.exit('field coverage failure')
    with TemporaryDirectory(dir='.') as d:
        p = Path(d)/'test.json'
        for path,value in cases:
            data = copy.deepcopy(cert)
            field,*keys = path.split('.')
            obj,key = data,field
            for i in keys:
                obj,key = obj[key],int(i)
            obj[key] = value
            p.write_text(json.dumps(data))
            result = run(p)
            if result.returncode!=1 or not result.stderr.startswith('REJECT:'):
                sys.exit('missing clean rejection for '+path+' '+result.stdout+result.stderr)
            print(path, result.stderr.strip())
    print('PASS: original accepted,',len(cases),'mutants rejected')

if __name__=='__main__':
    main()
