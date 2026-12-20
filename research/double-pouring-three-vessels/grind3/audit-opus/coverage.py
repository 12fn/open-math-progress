"""Contiguous-window coverage test: every prime q in a window of band K is given an M-safe triple
(M = 54 i.e. e = 54-K) by some G family row in its bin or its supplementary row; checked by safe.cpp."""
import subprocess, sys
from samples_util import is_prime
SAFE = sys.argv[1]; K = int(sys.argv[2]); where = sys.argv[3]; count = int(sys.argv[4])
B = 2**K
rows = []
for f in ['chains.txt', 'more.txt', 'last.txt']:
    rows += [tuple(map(int, l.split())) for l in open('../../grind2/' + f)]
sup = {}
for l in open(f'../b{K}.txt'):
    _, q, a, p, d = map(int, l.split()); sup[q] = (a, p, d)
if where == 'low': start, step = 5 * B + 1, 2
elif where == 'high': start, step = (28 * B - 1) // 5 | 1, -2
else: start, step = (int(float(where) * B)) | 1, 2
while start > (28 * B - 1) // 5: start -= 2
e = 54 - K; M = 54
def safe(a, b, c):
    if b <= 0 or c <= 0: return False
    return subprocess.run([SAFE, str(a), str(b), str(c), str(M)], capture_output=True).returncode == 0
def fam(n, a, p, d):
    r = -((a * p) // d); b = a * ((p * n) // d) + r * n; return a, b, n - a - b
q = start; done = 0; nsup = 0; fails = 0
while done < count and 5 * B < q < 5.6 * B:
    if is_prime(q):
        done += 1; n = q << e; how = None
        binq = (10000 * q) // B
        for (L, J, a, p, d) in rows:
            if L <= binq < J and q % a and safe(*fam(n, a, p, d)): how = ('G', a, p, d); break
        if how is None and q in sup:
            a, p, d = sup[q]
            if safe(*fam(n, a, p, d)): how = ('S', a, p, d); nsup += 1
        if how is None: fails += 1; print('UNCOVERED', K, q, 'insupp', q in sup, flush=True)
    q += step
print(f'K={K} window={where} primes={done} via_supplement={nsup} uncovered={fails} last_q={q}', flush=True)
