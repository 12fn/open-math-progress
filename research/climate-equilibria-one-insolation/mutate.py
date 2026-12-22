"""Run the unmodified standalone checkers on good and deliberately bad data."""
import json
import subprocess
import sys
import tempfile
from pathlib import Path

def run(script,data,expected=None):
    with tempfile.TemporaryDirectory(dir='.') as tmp:
        p = Path(tmp)/'certificate'
        p.write_text(data)
        r = subprocess.run([sys.executable,'-B',script,str(p)],capture_output=True,text=True)
        if expected is None:
            if r.returncode or 'PASS:' not in r.stdout:
                raise RuntimeError(r.stderr)
            print(r.stdout.splitlines()[-1])
        else:
            if r.returncode==0 or not r.stderr.rstrip().endswith('ValueError: '+expected):
                raise RuntimeError('mutation did not fail as intended\n'+r.stderr)
            print(script,'rejected:',expected)

profiles = Path('profiles.txt').read_text()
limit = Path('limit.json').read_text()
run('check_297.py',profiles)
run('check_limit.py',limit)
rows = profiles.splitlines()
def change(i,j,x):
    a = rows.copy()
    t = a[i].split()
    t[j] = x
    a[i] = ' '.join(t)
    return '\n'.join(a)
run('check_297.py',change(1,1,'.53816'),'fixed point test')
run('check_297.py',change(23,1,'.03'),'ordering')
run('check_297.py',change(0,0,'-34'),'temperature label')
run('check_297.py','\n'.join(rows[:-1]),'missing types')
run('check_limit.py',json.dumps(['.611631','.611632']),'slope bracket')
run('check_limit.py',json.dumps(list(reversed(json.loads(limit)))),'sea bracket')
