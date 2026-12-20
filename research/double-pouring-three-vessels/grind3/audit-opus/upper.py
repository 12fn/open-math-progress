"""Check all upper.txt strip rows (Theorem 21) with safe.cpp at e=min(13,60-K) and e=0."""
import subprocess, sys
from samples_util import is_prime
SAFE = sys.argv[1]; ok = bad = 0
for l in open('../upper.txt'):
    B, q, a, p, d = map(int, l.split()); K = B.bit_length() - 1
    assert B == 2**K and 0 < 28 * B - 5 * q <= 5 * 2**36
    for e in sorted({0, min(13, 60 - K)}):
        n = q << e; M = K + e; r = -((a * p) // d); b = a * ((p * n) // d) + r * n
        out = subprocess.run([SAFE, str(a), str(b), str(n - a - b), str(M)], capture_output=True, text=True)
        if out.returncode == 0: ok += 1
        else: bad += 1; print('FAIL', K, q, a, p, d, e, out.stdout.strip(), flush=True)
print('upper rows checked', ok + bad, 'safe', ok, 'fail', bad)
