#!/usr/bin/env python3
"""Run after ./lean/run. Reject a one-bit change to the Lean incidence data."""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

base = Path(__file__).resolve().parent
source = (base / 'Finite.lean').read_text()
if source.count('![341,') != 1:
    sys.exit('expected first P mask not found')

def run(path):
    return subprocess.run([str(base / 'run'), str(path)], capture_output=True, text=True)

if run(base / 'Finite.lean').returncode:
    sys.exit('original failed, run ./lean/run before this test')
with TemporaryDirectory(dir=base, prefix='trial') as tmp:
    path = Path(tmp) / 'Altered.lean'
    path.write_text(source.replace('![341,', '![340,'))
    result = run(path)
    output = result.stdout + result.stderr
    if result.returncode != 1 or 'Tactic `decide` proved that the proposition' not in output or "is false" not in output:
        sys.exit('expected rejection by kernel decision test, got\n'+output)
    print('PASS: a flipped incidence bit was rejected')
    print('\n'.join(line for line in output.splitlines() if 'error:' in line))
