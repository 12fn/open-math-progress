"""Test the public stdin interface, including errors that preserve Hadamardness."""
from pathlib import Path
import subprocess
import sys

raw = Path('family.txt').read_bytes()


def run(data, expected):
    r = subprocess.run([sys.executable, 'check.py'], input=data, capture_output=True)
    if expected is None:
        if r.returncode != 0 or not r.stdout.startswith(b'PASS:'):
            raise RuntimeError(r)
    elif r.returncode != 1 or not r.stderr.startswith(b'REJECT: ' + expected):
        raise RuntimeError(r)


def flip(c):
    return b'+' if c == ord('-') else b'-'


run(raw, None)
run(raw[37:], b'wrong row count')
run(raw + raw[:37], b'wrong row count')
run(b'0' + raw[1:], b'bad sign row')
run(raw[:35] + raw[36:], b'bad sign row')
size = 36*37
for k in range(8):
    start = k*size
    pos = start + 37*k + 35-k
    run(raw[:pos] + flip(raw[pos]) + raw[pos+1:], b'Hadamard')
    # Negating a whole column preserves the within-matrix Gram matrix.
    changed = bytearray(raw)
    for j in range(start+k, start+size, 37):
        changed[j:j+1] = flip(raw[j])
    run(changed, b'cross')
run(raw[:size]*2 + raw[2*size:], b'cross')
run(raw[37:74] + raw[:37] + raw[74:], b'affine formula')
print('PASS: positive control accepted and all corruptions rejected as expected')

coeff = Path('moments.txt').read_text().split()
for j in range(-1, 9):
    candidate = coeff.copy()
    if j >= 0:
        candidate[j] = str(int(candidate[j]) + 1)
    proc = subprocess.run([sys.executable, 'check_moments.py'],
                          input=' '.join(candidate), text=True, capture_output=True)
    if j == -1:
        if proc.returncode != 0 or not proc.stdout.startswith('PASS:'):
            raise RuntimeError(proc)
    elif proc.returncode != 1 or not proc.stderr.startswith('REJECT: coefficient'):
        raise RuntimeError(proc)
print('PASS: moment coefficients accepted and every one-coordinate increment rejected')

if sys.argv[1:] == ['--fixed']:
    # The fixed checker also verifies the supplied lower bound on its own.
    for data, reason in [(raw, b''), (b'0'+raw[1:], b'format'),
                         (flip(raw[0])+raw[1:], b'parity'),
                         (raw[:37]*2+raw[74:], b'within'),
                         (raw[:size]*2 + raw[2*size:], b'cross')]:
        proc = subprocess.run(['./fixed'], input=data, capture_output=True)
        if reason:
            if proc.returncode != 1 or proc.stderr != b'REJECT: ' + reason + b'\n':
                raise RuntimeError(proc)
        elif proc.returncode != 0 or not proc.stdout.startswith(b'PASS:'):
            raise RuntimeError(proc)
        else:
            print(proc.stdout.decode().strip())
    print('PASS: C++ accepted the original and rejected all four mutations')
