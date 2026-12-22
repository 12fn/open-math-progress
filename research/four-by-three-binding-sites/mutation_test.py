"""Damage the certificate in seven ways and require check.py to reject each one
for the intended reason. Works in the system's temporary directory."""
import json
import subprocess
import sys
from copy import deepcopy
from tempfile import TemporaryDirectory
from pathlib import Path

here = Path(__file__).resolve().parent
original = json.loads((here/'certificates'/'certificate.json').read_text())

def run(name, edit, reason):
    trial = deepcopy(original)
    edit(trial)
    with TemporaryDirectory() as d:
        path = Path(d)/'test.json'
        path.write_text(json.dumps(trial))
        r = subprocess.run([sys.executable, '-B', str(here/'check.py'), str(path)],capture_output=True,text=True)
    ok = (r.returncode==0 and 'PASS' in r.stdout) if reason is None else (
        r.returncode!=0 and r.stderr.strip().endswith('ValueError: '+reason))
    if not ok:
        raise RuntimeError(name+' unexpected result\n'+r.stdout+r.stderr)
    print(name, 'accepted' if reason is None else 'rejected ('+reason+')')

run('control',lambda data:None,None)
run('drop facet orbit',lambda data:data[0].pop(0),'too few facets')
run('repeat facet',lambda data:data[0].append(data[0][0]),'duplicate orbit')
run('drop face orbit',lambda data:data[1].pop(),'missing face')
run('change torsion relation',lambda data:data[1][0][3].__setitem__(0,1),'torsion relation')
run('change exponent',lambda data:data[1][2][4][0][2].__setitem__(1,1),'term relation')
run('drop term',lambda data:data[1][0][4].pop(),'missing term')
run('change determinant',lambda data:data[1][1].__setitem__(-1,7),'determinant fingerprint')
