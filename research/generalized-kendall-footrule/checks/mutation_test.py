"""Exercise the checker through its CLI, including with Python assertions off."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys
import json

root = Path(__file__).resolve().parent
source = (root/'certificate.json').read_text()


def check(doc, label, expected, checker='check.py'):
    path.write_text(json.dumps(doc))
    result = subprocess.run([sys.executable, '-B', '-O', str(root/checker), str(path)],
                            text=True, capture_output=True)
    if result.returncode != (0 if expected is None else 1) or (
        expected is not None and result.stderr.strip() != 'REJECT ' + expected):
        sys.exit(f'{label} unexpected response {result!r}')
    print(label, (result.stderr or result.stdout).strip())


with TemporaryDirectory(dir=root) as tmp:
    path = Path(tmp)/'input.json'
    check(json.loads(source), 'original', None)
    for label, route, value, reason in [
        ('duplicate rank', ('six','rank',0), 3, 'permutation'),
        ('off diagonal zero', ('six','D',0,1), 0, 'symmetry'),
        ('negative weight', ('six','weight',0), -1, 'positive parameters'),
        ('increment', ('six','delta',0), 1, 'coordinates'),
        ('first prefix', ('six','first',2), 101, 'six first'),
        ('second prefix', ('six','second',2), 102, 'six second'),
        ('sign', ('six','signed',1), -1, 'six signed'),
        ('interval substitution', ('six','F'), 1014, 'six F'),
        ('wrong inverse', ('rotation','inverse_raw'), 208, 'rotation inverse_raw'),
        ('inversion', ('six','inversions',0,1), 4, 'six inversions'),
        ('Kendall total', ('six','K'), 710, 'six K'),
        ('family', ('family_q101',4,2), 6795, 'family footrule')]:
        doc = json.loads(source)
        part = doc
        for key in route[:-1]:
            part = part[key]
        part[route[-1]] = value
        check(doc, label, reason)
    doc = json.loads(source)
    d = doc['six']['D']
    d[0][1] = d[1][0] = 103
    check(doc, 'symmetric nonmetric', 'triangle')
    bounds = (root/'bounds.json').read_text()
    check(json.loads(bounds), 'bounds', None, 'check_bounds.py')
    for label in ('coverage','potential','negative multiplier','coefficient'):
        doc = json.loads(bounds)
        y,t = doc['43210']
        if label == 'coverage':
            del doc['43210']
        elif label == 'potential':
            y[0] = '3'
        elif label == 'negative multiplier':
            t[0][-1] = '-1'
        else:
            t.clear()
        check(doc, label, label, 'check_bounds.py')
