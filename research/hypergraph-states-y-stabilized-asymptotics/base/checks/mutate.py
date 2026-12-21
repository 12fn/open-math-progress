"""Black-box mutation tests. Check that both verifiers accept the original first."""
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def mutations(rows):
    for label, pos in [('endpoint', 0), ('odd', 1), ('interior', 2), ('winning value', 24)]:
        defect = copy.deepcopy(rows)
        defect[0][3][pos] += 1
        yield label, defect
    defect = copy.deepcopy(rows)
    defect[0][2] = 0
    yield 'wrong optimizer', defect
    defect = copy.deepcopy(rows)
    defect[0][1] += 1
    yield 'wrong length', defect
    yield 'missing case', rows[1:]
    yield 'duplicate case', [rows[0], *rows]


original = Path('checks/cert.json')
rows = json.loads(original.read_text(encoding='ascii'))
for checker in ('checks/check.py', 'checks/spectral.py'):
    cmd = [sys.executable, checker]
    subprocess.run(cmd + [str(original)], check=True)
    for label, data in mutations(rows):
        with tempfile.NamedTemporaryFile(mode="w", dir="checks", suffix=".json") as tmp:
            json.dump(data, tmp)
            tmp.flush()
            run = subprocess.run(cmd + [tmp.name], capture_output=True, text=True)
        if run.returncode != 1 or not run.stderr.startswith('REJECT '):
            sys.exit(f'{checker} failed mutation test {label} {run}')
        print(checker, label, run.stderr.strip(), flush=True)
