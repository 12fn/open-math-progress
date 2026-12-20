"""Check every supplementary row b38..b41 at the largest relevant e (M=54) and at e=13 (M=K+13)."""
import subprocess, sys
from concurrent.futures import ThreadPoolExecutor
SAFE = sys.argv[1]
jobs = []
for K in range(38, 42):
    for l in open(f'../b{K}.txt'):
        B, q, a, p, d = map(int, l.split())
        assert B == 2**K
        for e in sorted({54 - K, 13}):
            n = q << e; r = -((a * p) // d); b = a * ((p * n) // d) + r * n
            jobs.append((K, q, a, b, n - a - b, e + K))
def run(j):
    K, q, a, b, c, M = j
    if b <= 0 or c <= 0: return (j, False, 'nonpositive')
    r = subprocess.run([SAFE, str(a), str(b), str(c), str(M)], capture_output=True, text=True)
    return (j, r.returncode == 0, r.stdout.splitlines()[0])
ok = bad = 0
with ThreadPoolExecutor(3) as ex:
    for j, good, out in ex.map(run, jobs):
        if good: ok += 1
        else: bad += 1; print('FAIL', j, out, flush=True)
print('rows checked', ok + bad, 'safe', ok, 'fail', bad)
