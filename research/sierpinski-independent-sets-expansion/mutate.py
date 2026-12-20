"""Black-box test of the command-line verifier on local temporary inputs."""
from copy import deepcopy
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import sys
import json


with TemporaryDirectory(dir='.') as tmp:
    path = Path(tmp)/'candidate.json'
    program = 'check.py'
    def invoke(doc, valid=False):
        path.write_text(json.dumps(doc))
        p = run([sys.executable,'-I',program,str(path)],capture_output=True,text=True)
        if valid:
            if p.returncode!=0 or not p.stdout.startswith('PASS '):
                raise SystemExit('checker failed control: '+p.stderr)
        elif p.returncode!=1 or not p.stderr.startswith('REJECT '):
            raise SystemExit('mutation accepted or abnormal exit: '+str(doc)+' '+p.stderr)
    src = json.loads(Path('certificate.json').read_text())
    invoke(src,valid=True)
    count = 0
    for key, row in src.items():
        for j, v in enumerate(row):
            bad = deepcopy(src)
            bad[key][j] = str(Fraction(v)+Fraction(1,997))
            invoke(bad)
            count += 1
    printed = deepcopy(src)
    printed['scaled'][2] = '17/48'
    printed['residual'][0] = '0'
    invoke(printed)
    missing = deepcopy(src)
    del missing['logI']
    invoke(missing)
    print('PASS  control accepted, all',count,'single changes, printed coefficient with zero residual, and missing field rejected')
    program = 'verify_interval.py'
    src = json.loads(Path('interval.json').read_text())
    invoke(src,valid=True)
    for key, value in src.items():
        bad = deepcopy(src)
        bad[key] = '128/8192' if key=='r' else value+1
        invoke(bad)
    print('PASS  interval control accepted and each field mutation rejected')
