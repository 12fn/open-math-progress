# Exact z_N for N=3..7 by the stage recursion (validated in brute.py), vs the sandwich (4).
import math, itertools
from decimal import Decimal, getcontext
from brute import graph_degree_table
getcontext().prec = 50
D = Decimal

def z_exact(N, stages=14):
    tab = list(graph_degree_table(N).items())
    a = [D(1), D(1)] + [D(0)] * (N - 1); L = D(0)  # true a = exp(L)*a
    res = []
    for s in range(1, stages + 1):
        b = []
        for k in range(N + 1):
            tot = D(0)
            for deg, c in tab:
                p = D(c)
                for i in range(N):
                    x = deg[i] + (1 if i < k else 0)
                    p *= a[x]
                    if p == 0: break
                tot += p
            b.append(tot)
        mx = max(b); a = [x / mx for x in b]; L = N * L + mx.ln()
        tot = sum(D(math.comb(N, k)) * a[k] for k in range(N + 1))
        V = (N ** (s + 1) + N) // 2
        res.append((L + tot.ln()) / V)
    return res

def I(m):
    x, y = 1, 1
    for j in range(2, m + 1): x, y = y, y + (j - 1) * x
    return y if m >= 1 else 1

def sandwich(N, grid=4000):
    In = [I(m) for m in range(N + 1)]
    up = D(sum(math.comb(N, k) * In[N - k] ** 2 for k in range(N + 1))).ln()
    best = None
    lIN = D(In[N]).ln()
    lI = [D(x).ln() for x in In]
    # maximize lower bound over r (scan log r around N^-1/2)
    for j in range(grid + 1):
        r = D(N) ** D(-0.5) * (D(j) / grid * 3 + D('0.05'))
        p = r * r / (1 + r * r)
        lr = r.ln()
        Eh = sum(D(math.comb(N, k)) * p ** k * (1 - p) ** (N - k) * (lI[N - k] - lIN - k * lr) for k in range(N + 1))
        lo = 2 * lIN + N * (1 + r * r).ln() + 2 * Eh
        if best is None or lo > best: best = lo
    return best / N ** 2, up / N ** 2

if __name__ == '__main__':
    for N in range(3, 8):
        zs = z_exact(N, 10 if N < 7 else 7)
        lo, hi = sandwich(N, 600)
        print(f"N={N} z(stage s) last three: {[f'{float(x):.15f}' for x in zs[-3:]]}")
        print(f"     sandwich lo={float(lo):.15f} hi={float(hi):.15f} inside={lo <= zs[-1] <= hi}")
