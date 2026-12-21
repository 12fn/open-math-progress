"""Tie Lean's decimal theorem to the certificates and exercise the kernel on a bad row."""
from ast import literal_eval
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import re

source = Path("lean/Hultman.lean").read_text()
definitions, literals = source.split("theorem checked : allRows 30 = ")
rows = literal_eval(re.sub(r"--[^\n]*", "", literals.split(":= by decide +kernel")[0]).strip())
if len(rows) != 30 or any(len(group) != 4 for group in rows):
    raise ValueError("unexpected theorem dimensions")

for i in range(4):
    table = Path(f"certificates/A{264614+i}.txt").read_text().splitlines()
    for n, group in enumerate(rows, 1):
        if [n] + group[i] != list(map(int, table[n-1].split())):
            raise ValueError(("decimal literal mismatch", i, n))
print("Lean decimal statement matches all four files through n=30.", flush=True)

# Test the first new unsigned 3-break row with its last two cells shifted by one.
bad = rows[13]
bad[0][-2] += 1
bad[0][-1] -= 1
with TemporaryDirectory(dir="lean") as folder:
    path = Path(folder) / "Mutant.lean"
    path.write_text(definitions + f"example : lines 14 = {bad} := by decide +kernel\nend\nend Hultman\n")
    test = run(["lean/run.sh", str(path)], text=True, capture_output=True)
    log = test.stdout + test.stderr
    if test.returncode != 1 or "Tactic `decide` proved that" not in log or "is false" not in log:
        raise RuntimeError(log)
    print("PASS kernel rejected the modified row at n=14.")
