"""Negative controls: perturbed supplementary witnesses should often be rejected by safe.cpp."""
import random, subprocess, sys
SAFE = sys.argv[1]; random.seed(3)
rows = [tuple(map(int, l.split())) for K in range(38, 42) for l in open(f'../b{K}.txt')]
rej = {'p+1': 0, 'b+1': 0, 'b+a': 0}; tot = 0
for (B, q, a, p, d) in random.sample(rows, 25):
    K = B.bit_length() - 1; e = 54 - K; n = q << e; M = 54; tot += 1
    def run(a_, b_):
        try:
            return subprocess.run([SAFE, str(a_), str(b_), str(n - a_ - b_), str(M)], capture_output=True, timeout=30).returncode != 0
        except subprocess.TimeoutExpired:
            rej['timeout'] = rej.get('timeout', 0) + 1; return False
    r = -((a * (p + 1)) // d); b = a * (((p + 1) * n) // d) + r * n
    rej['p+1'] += run(a, b)
    r = -((a * p) // d); b = a * ((p * n) // d) + r * n
    rej['b+1'] += run(a, b + 1); rej['b+a'] += run(a, b + a)
print('perturbed rows', tot, 'rejected:', rej)
