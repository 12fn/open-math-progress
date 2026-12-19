"""Require acceptance of the original and rejection of each separate mutation."""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
csv = here / "maxima.csv"
check = [sys.executable, str(here / "check.py")]
subprocess.run(check + [str(csv)], check=True)
lines = csv.read_text(encoding="ascii").splitlines()
with TemporaryDirectory(dir=here) as tmp:
    path = Path(tmp) / "mutant.csv"
    for field in range(1, 5):
        changed = lines.copy()
        row = changed[-1].split(",")
        row[field] = str(int(row[field]) + 1)
        changed[-1] = ",".join(row)
        path.write_text("\n".join(changed) + "\n", encoding="ascii")
        proc = subprocess.run(check + [str(path)], capture_output=True, text=True)
        if proc.returncode != 1 or not proc.stderr.startswith("REJECT n=13:"):
            sys.exit(f"mutation of field {field} did not trigger the required rejection: {proc}")
        print(proc.stderr.strip())
print("PASS all four single-field mutations rejected")
