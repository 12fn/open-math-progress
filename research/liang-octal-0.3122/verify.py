#!/usr/bin/env python3
"""Run the independent checks and audit the copies of the data in the write-up."""
from pathlib import Path
import os
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
os.chdir(root)
os.environ['TMPDIR'] = str(root)
if hasattr(os, 'sched_getaffinity'):
    os.sched_setaffinity(0, sorted(os.sched_getaffinity(0))[:4])
python = sys.executable
for script in ('check.py', 'mutate.py'):
    subprocess.run([python, '-O', script], check=True)

data = Path('certificate.txt').read_bytes()
if subprocess.check_output([python, 'generate.py']) != data:
    sys.exit('Data regeneration mismatch')
lines = data.decode('ascii').splitlines()
paper = Path('proof.md').read_text()
masks = re.findall(r'^[0-9a-f]{65}$', paper, re.M)
rows = re.findall(r'^ +(\d) +([PN]{7}) +([PN]{7})$', paper, re.M)
if masks != lines[:9] or rows != list(zip('0123456', lines[9:16], lines[16:])):
    sys.exit('Printed certificate mismatch')
lean = Path('lean/Liang.lean').read_text()
numbers = [int(x, 16) for x in re.findall(r'0x([0-9a-f]+)', lean)]
tables = [int(''.join(lines[i:i+7])[::-1].replace('P','1').replace('N','0'), 2)
          for i in (9,16)]
if numbers != tables + [int(x, 16) for x in lines[:9]]:
    sys.exit('Lean data mismatch')
print('PASS: regeneration and copies in proof.md and Lean', flush=True)
subprocess.run([python, 'lean/check.py'], check=True)
