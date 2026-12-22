"""Perturb each bound by one ticket in the optimistic direction."""
from fractions import Fraction
from pathlib import Path
import json, subprocess, sys

rows = json.loads(Path('certificates.json').read_text())
def run(data):
    return subprocess.run([sys.executable, "check.py", "/dev/stdin"],
                          input=json.dumps(data), text=True, capture_output=True)
run(rows).check_returncode()
for i,c in enumerate(rows):
    for key,depth,sign in [('lower7',7,1), ('upper15',15,-1)]:
        bad = [row.copy() for row in rows]
        bad[i][key] = str(Fraction(c[key])+Fraction(sign,Fraction(c['w']).denominator**depth))
        result = run(bad)
        if result.returncode == 0 or "ValueError: false probability bound" not in result.stderr:
            raise RuntimeError((bad, result))
        print("rejected", i+1, key)
