#!/usr/bin/env python3
"""Replay Liang.lean, audit its endpoints, then run negative controls."""
from pathlib import Path
import os
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
fc = Path(os.environ.get('FC', '~/lean/formal-conjectures')).expanduser()
toolchain = (fc / 'lean-toolchain').read_text().strip()
if toolchain != 'leanprover/lean4:v4.33.1':
    sys.exit('Expected the Lean 4.33.1 toolchain')
lean = ['lean', '+' + toolchain, '-j', '3', '-M', '8192']
src = root / 'Liang.lean'
code = src.read_text()
bad = re.search(r'\b(?:sorry|admit|native_decide|axiom|implemented_by|extern)\b', code)
if bad:
    sys.exit('Forbidden construct: ' + bad.group())
subprocess.run(lean + ['--version'], check=True)
ok = subprocess.run(lean + [str(src)], capture_output=True, text=True)
print(ok.stdout, end='', flush=True)
if ok.returncode or ok.stderr or 'warning:' in ok.stdout:
    sys.exit('Lean failure or diagnostic: ' + ok.stderr)
for name in ['table_rule', 'conjecture_4_1', 'sharpness']:
    m = re.search(rf"^'Liang\.{name}' depends on axioms: \[(.*)\]$", ok.stdout, re.M)
    if not m or set(m[1].split(', ')) - {'propext', 'Quot.sound', 'Classical.choice'}:
        sys.exit('Axiom audit failed for ' + name)

# Keep exactly the original code through the finite theorem, but flip bit 0
# of one of the two specified hex literals. Avoid cascading errors downstream.
prefix = code.split('theorem small', 1)[0] + '\nend Liang\n'
for label, marker in [('terminal outcome', '| 0 => '), ('near table', 'if close then ')]:
    lit = re.search(re.escape(marker) + r'0x[0-9a-f]+', prefix)
    pos = lit.end() - 1
    broken = prefix[:pos] + format(int(prefix[pos], 16) ^ 1, 'x') + prefix[pos+1:]
    result = subprocess.run(lean + ['--stdin'], input=broken, text=True, capture_output=True)
    msg = result.stdout + result.stderr
    if (result.returncode != 1 or 'Tactic `decide` proved' not in msg or
            'box a b' not in msg or 'is false' not in msg):
        sys.exit('Unexpected mutation result for ' + label + ': ' + msg)
    print('PASS: Lean rejected the corrupted ' + label, flush=True)
