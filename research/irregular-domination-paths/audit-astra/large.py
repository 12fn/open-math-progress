"""Reproduce the selected positive certificates for 59..120 with ./wide.

The target sizes and optional windows are the successful settings from
exploration. This script makes no minimality claims. No negative result
from any restricted or time-limited search is used in the audit.
"""
import subprocess
from pathlib import Path
from math import isqrt

here = Path(__file__).resolve().parent
plus_one = {70, 72, 83, 85, 94, 96, 98, 100, 107, 109, 111, 113, 118, 120}
window = {103:0, 105:0, 114:1, 116:1}
for n in range(59, 121):
    lb = 4*n+3-isqrt(12*n*n+18*n+7)
    k = lb + (n in plus_one)
    cmd = [str(here/'wide'), 'witness', str(n), str(k)]
    if n in window:
        cmd.append(str(window[n]))
    row = subprocess.check_output(cmd, text=True)
    if row.split()[5] != 'YES':
        raise RuntimeError(f'No witness for {n} at size {k}')
    print(row, end='', flush=True)
