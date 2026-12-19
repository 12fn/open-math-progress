"""Own recomputation of the counting lower bounds (proof.md sections 1, 5, 6)."""
import sys, os, itertools
from math import comb, ceil
def f(q, x):
    if x == 0: return 0
    best = 0
    for j in range(1, q + 2):
        num = 2*j*(q+1)*x - x*(x-1); den = j*(j+1)
        best = max(best, -((-num)//den))
    return best
def f_brute(q, x):
    """least H such that integer d_1..d_H in [1, x] can have sum (q+1)x and sum of squares exactly <= x(q+x):
    min square sum for H slots is balanced; need min_sq(H) <= x(q+x) (Cauchy/convexity)."""
    if x == 0: return 0
    M = (q+1)*x
    for H in range(1, 10**7):
        d, r = divmod(M, H)
        if (H-r)*d*d + r*(d+1)**2 <= x*(q+x): return H
def eq4(q, k): return q*q+q+1 <= 3*k*2**(k-4)
# ---- order 7, k = 6 -------------------------------------------------
q, k = 7, 6; n = 57
tab = [f(q, x) for x in range(1, 17)]
assert tab == [f_brute(q, x) for x in range(1, 17)]
print('f table q=7:', tab)
pure_bound = (k+1)*2**(k-3)  # s=1 point-only colour: (k+s)2^(k-s-2)
print('pure-colour capacity (s=1):', pure_bound, '< n=57 ?', pure_bound < n)
# min sum f over 6 classes with sizes in 1..16 summing to 57
INF = 10**9; D = [0] + [INF]*n
for _ in range(k):
    D2 = [INF]*(n+1)
    for s in range(n+1):
        for x in range(1, 17):
            if x <= s and D[s-x] + tab[x-1] < D2[s]: D2[s] = D[s-x] + tab[x-1]
    D = D2
print('D_6(57) =', D[n])
lst = sorted([r for r in range(k) for _ in range(comb(k-1, r))], reverse=True)  # subset sizes on k-1 symbols, one copy
allc = sorted(lst*k, reverse=True)
print('total upper bound (largest 2n of k copies) =', sum(allc[:2*n]), ' lower bound 2*D =', 2*D[n], ' contradiction:', 2*D[n] > sum(allc[:2*n]))
# ---- inequality (4) exclusions --------------------------------------
print('(4) exclusions listed in proof:', [(qq, kk, not eq4(qq, kk)) for qq, kk in [(3,4),(5,5),(8,6),(9,6),(13,7)]])
# ---- section 6 weighted test for small orders -------------------------
def weighted_min(q, k, w):
    n = q*q+q+1; cap = 2**(k-2)
    fx = [f(q, x) for x in range(cap+1)]
    U = []
    for i in range(k):
        ws = sorted((sum(w[j] for j in S) for r in range(k) for S in itertools.combinations([j for j in range(k) if j != i], r)), reverse=True)
        pref = [0]
        for v in ws: pref.append(pref[-1]+v)
        U.append(pref)
    # z_1 >= ... >= z_k, cost_i(z) = w_i f(z) - U_{k+1-i}(z) (1-indexed) ; DP over i with upper cap
    INF = float('inf')
    # dp[b][s]: min cost for processed prefix with last value b, sum s
    prev = {}
    for z in range(cap+1):
        prev[(z, z)] = w[0]*fx[z] - U[k-1][z]
    for i in range(1, k):
        # prefix-min over last value >= z
        best = {}
        cur = {}
        # sort states by last value descending for prefix minima
        bylast = {}
        for (b, s), c in prev.items(): 
            if c < bylast.get((b, s), INF): bylast[(b, s)] = c
        # M[z][s] = min over b >= z of prev[(b,s)]
        M = [[INF]*(n+1) for _ in range(cap+2)]
        for (b, s), c in prev.items():
            if s <= n and c < M[b][s]: M[b][s] = c
        for z in range(cap-1, -1, -1):
            row, nxt = M[z], M[z+1]
            for s in range(n+1):
                if nxt[s] < row[s]: row[s] = nxt[s]
        cur = {}
        cost = [w[i]*fx[z] - U[k-1-i][z] for z in range(cap+1)]
        for z in range(cap+1):
            Mz = M[z]
            for s in range(n+1-z):
                if Mz[s] < INF:
                    v = Mz[s] + cost[z]
                    if v < cur.get((z, s+z), INF): cur[(z, s+z)] = v
        prev = cur
    return min(c for (b, s), c in prev.items() if s == n)
cert = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'certificates', 'rank.txt')
for line in open(cert):
    a = list(map(int, line.split()))
    if not a: continue
    qq, kk, w = a[0], a[1], a[2:]
    if qq > int(sys.argv[1] if len(sys.argv) > 1 else 23): continue
    assert w == sorted(w, reverse=True)
    m = weighted_min(qq, kk, w)
    print('weighted test q=%d k=%d weights=%s min D=%s -> excludes k: %s' % (qq, kk, w, m, m > 0), flush=True)
