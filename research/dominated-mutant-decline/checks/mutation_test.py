"""Run the real verifiers against deliberately invalid inputs, in this tree."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess
import sys

root = Path(__file__).resolve().parent


def reject(command, expected):
    p = subprocess.run(command, cwd=root, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if p.returncode == 0 or expected not in p.stdout:
        raise RuntimeError((p.returncode, p.stdout))
    print("Rejected as expected:", expected)


with TemporaryDirectory() as tmp:
    bad = Path(tmp) / 'counts.json'
    claims = json.loads((root / 'counts.json').read_text())
    claims["cadb"][0] -= 1
    bad.write_text(json.dumps(claims))
    reject([sys.executable, "check_counts.py", str(bad)], "count mismatch for cadb")

    claims = json.loads((root / "extension.json").read_text())
    claims["failures"] = 1
    bad.write_text(json.dumps(claims))
    reject([sys.executable, "check_extension.py", str(bad)], "wrong extension totals")

    if '--lean' not in sys.argv:
        sys.exit(0)
    lean = (root.parent / 'lean/Dominated.lean').read_text()
    before = 'g.a * (g.b - g.a) /'
    if lean.count(before) != 1:
        raise ValueError("mutation point changed")
    corrupted = Path(tmp) / 'Bad.lean'
    corrupted.write_text(lean.replace(before, 'g.a * (g.a - g.b) /'))
    reject(['bash', '../lean/run.sh', str(corrupted)], "unsolved goals")
