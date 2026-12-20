"""Match the matrix to disk and demand a kernel rejection for a damaged copy."""
from pathlib import Path
import re, subprocess, sys
original = Path("lean/Witness.lean").read_text()
matrix = re.findall(r"^  \(([0-8]),([0-8]),([0-8]),([0-8])\)", original, re.M)
rows = [''.join(row) for row in zip(*matrix)]
if rows != Path("cert/generator.txt").read_text().splitlines():
    raise ValueError("Matrix mismatch between Lean and certificate")
prefix = original.split("theorem good0")[0]
damaged = re.sub(r"^  \([0-8],", "  (0,", prefix, flags=re.M)
path = Path(sys.argv[1])/'Damaged.lean'
path.write_text(damaged+'\nend Witness\n')
test = subprocess.run(['./lean/run',str(path)],capture_output=True,text=True)
diagnostic = test.stdout+test.stderr
if test.returncode == 0 or 'decide' not in diagnostic or 'sweep 1' not in diagnostic:
    raise ValueError('Unexpected mutation result '+diagnostic)
print('Matrix matched. Kernel decision rejected the damaged first row.')
