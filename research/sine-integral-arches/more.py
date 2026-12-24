"""More starting points, with multi-precision numbers but without certified error bounds. Needs mpmath (and gmpy2 for speed).
Usage: python3 more.py [N]   (N zeros of si and of Ci, default 900: about half a minute)
For every tail that starts at the index K it looks at all differences that use the first N areas."""
import sys
from mpmath import mp, mpf, pi, si, ci, sin, cos, atan, nstr
N = int(sys.argv[1]) if len(sys.argv) > 1 else 900; hi = int(.62 * N) + 40
def newton(F, dF, x):
    mp.dps = p = 15; x = mpf(x)
    for _ in range(4): x -= F(x) / dF(x)
    while p < hi: p = min(2 * p - 4, hi); mp.dps = p + 5; x -= F(x) / dF(x)
    mp.dps = hi; return x
def start(c): return c + atan(1 / (c + .5))
mp.dps = hi
Z = [mpf(0)] + [newton(lambda x: si(x) - pi / 2, lambda x: sin(x) / x, start((k - .5) * pi) if k > 1 else 1.9264) for k in range(1, N)]
C = [newton(ci, lambda x: cos(x) / x, start(k * pi) if k else .6165) for k in range(N)]
A = [abs(cos(Z[k + 1]) - cos(Z[k])) for k in range(N - 1)]; B = [abs(sin(C[k + 1]) - sin(C[k])) for k in range(N - 1)]
for name, S, first in (('A', A, 0), ('B', B, 1)):
    for K in range(first, 3):
        D = S[K - first:]; m = 0
        while D and min(D) > 0: D = [D[i] - D[i + 1] for i in range(len(D) - 1)]; m += 1
        i = next((i for i, d in enumerate(D) if d <= 0), None)
        print(f'|{name}_k|, k >= {K}: ' + (f'first negative difference: order {m} at k = {K + i}, value {nstr(D[i], 8)}' if D else f'none up to order {m - 1}'), flush=True)
