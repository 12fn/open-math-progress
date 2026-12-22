"""Negative tests. Corrupted certificates, and checkers with altered constants, must all be rejected."""
import copy
import json
import os
import pathlib
import subprocess
import sys
import tempfile

os.chdir(pathlib.Path(__file__).resolve().parent)

def rejected(name, script, path):
    r = subprocess.run([sys.executable, '-B', '-O', str(script), str(path)], capture_output=True, text=True)
    if r.returncode != 1 or 'ValueError: ' not in r.stderr:
        raise SystemExit('NOT REJECTED: '+name)
    print('rejected:', name, '|', r.stderr.splitlines()[-1])

with open('certificate.json') as f:
    ONE = json.load(f)
with open('certificate30.json') as f:
    TWO = json.load(f)

def bubble(p):           # add 10^-12 u(1-u), which leaves both ends of the piece unchanged
    p[1] += 10**24
    p[2] -= 10**24

first = {
    'missing schedule': lambda d: d.pop('0.5'),
    'initial value': lambda d: d['0'][0][0].__setitem__(0, 10**36+1),
    'seam': lambda d: d['0'][1][3].__setitem__(0, d['0'][1][3][0]+1),
    'state bubble': lambda d: bubble(d['0'][0][0]),
    'tangent bubble': lambda d: bubble(d['0'][0][3]),
    'bubble in the last piece': lambda d: bubble(d['0.4998721'][23][1]),
    'swapped schedules': lambda d: d.update({'0': d['1'], '1': d['0']}),
    'neighbouring schedules swapped': lambda d: d.update({'0.4998720': d['0.4998721'], '0.4998721': d['0.4998720']}),
    'dropped piece': lambda d: d['1'].pop(),
    'float coefficient': lambda d: d['1'][5][0].__setitem__(26, 0.0),
}

def raise_state(d, case, day, k, i):
    d[case][day][k][0][i] = d[case][day][k][0][i]*102//100+2

second = {
    'raised start': lambda d: d['N30'][0]['0'][0].__setitem__(0, 5000001),
    'raised state, day 1': lambda d: raise_state(d, 'N30', 1, '1', 1),
    'raised state, day 15': lambda d: raise_state(d, 'N30', 15, '10', 0),
    'raised state, last day': lambda d: raise_state(d, 'N30', 30, '20', 1),
    'lowered final state': lambda d: d['N30'][30]['20'][0].__setitem__(1, 100),
    'raised state, two windows': lambda d: raise_state(d, 'N2', 2, '1', 0),
    'deleted dose count': lambda d: d['N30'][25].pop('17'),
    'emptied dose count': lambda d: d['N30'][25].update({'17': []}),
    'dropped day': lambda d: d['N30'].pop(10),
    'negative entry': lambda d: d['N30'][3]['1'][0].__setitem__(0, -1),
    'missing case': lambda d: d.pop('N2'),
}

# One wrong constant at a time in a copy of each checker. Each change moves the true answer enough to matter.
altered = {
    'verify.py': [('F(1,1000)', 'F(1,999)'), ('3,F(1,500)', 'F(3001,1000),F(1,500)'),
                  ('[F(-4,5)]', '[F(-81,100)]'), ('F(-1,100),add(n1', 'F(-1,99),add(n1'),
                  ('5069160257,        -210', '5069160257,        -213'), ('-16*i', '-15*i')],
    'verify30.py': [('F(9, 10), F(1, 1000)', 'F(1, 10), F(1, 10)'), ('F(1, 20), F(29, 100)', 'F(1, 5), F(29, 100)'),
                    ('F(1, 20), F(29, 100)', 'F(1, 20), F(1, 100)'), ('W = F(1, 50)', 'W = F(1, 5)'),
                    ('alpha/3*dose**2', 'alpha*3*dose**2')],
}
count = 0
with tempfile.TemporaryDirectory() as tmp:
    bad = pathlib.Path(tmp)/'bad.json'
    for script, original, changes in [('verify.py', ONE, first), ('verify30.py', TWO, second)]:
        for name, change in changes.items():
            data = copy.deepcopy(original)
            change(data)
            bad.write_text(json.dumps(data))
            rejected(f'{script}, {name}', script, bad)
            count += 1
    for script, edits in altered.items():
        source = pathlib.Path(script).read_text()
        for old, new in edits:
            if source.count(old) != 1:
                raise SystemExit(f'pattern not unique in {script}: {old}')
            copy_path = pathlib.Path(tmp)/'altered.py'
            copy_path.write_text(source.replace(old, new))
            rejected(f'{script} with {old} -> {new}', copy_path,
                     'certificate.json' if script == 'verify.py' else 'certificate30.json')
            count += 1
print(count, 'corruptions, all rejected')
