"""T1 random general laws + T2 own projection of paper §3-4 with exact checks."""
from mydp import *
import sys
rng = random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1)

def project(k, lst):
    """My implementation of normalize/cap/terminal/threshold rounding.
    Returns (A, D, rowlist) with D=1+P_k(rows)."""
    v = online(k, lst); s = v[1]
    X = [[(x/s, p) for x, p in law] for law in lst]
    h = len(X)
    # one-place values u_i
    u = [F(0)]*(h+1)
    for i in range(h-1, -1, -1):
        u[i] = sum(p*max(u[i+1], x) for x, p in X[i])
    assert u[0] == 1
    W = [norm([(min(x, u[i+1]), p) for x, p in X[i]]) for i in range(h)]
    # (5): P <= 1 + P_k(W)
    P = prophet(k, X); PW = prophet(k, W)
    assert P <= 1 + PW, "eq5"
    # (6): capped list + terminal T_J has same online values
    J = 7
    T = norm([(J, F(1, J)), (0, 1-F(1, J))])
    vt = online(k, W[:-1]+[T]); vo = online(k, X)
    assert vt[1:] == vo[1:], ("eq6", vt, vo)
    # threshold rounding, backwards
    a = [F(1)] + [F(0)]*(k-1)          # marginals from T_J
    rows = []
    for i in range(h-2, -1, -1):
        law = W[i]
        mass = {}
        for x, p in law:
            x = max(x, a[k-1])
            # find bracketing thresholds a_{l} >= x >= a_{l+1}
            if x in a:
                mass[x] = mass.get(x, 0) + p; continue
            hi = min(t for t in a if t >= x); lo = max(t for t in a if t <= x)
            w = (x-lo)/(hi-lo)
            mass[hi] = mass.get(hi, 0) + p*w; mass[lo] = mass.get(lo, 0) + p*(1-w)
        newlaw = norm(list(mass.items()))
        rows.append(newlaw)
        # update via (8): a'_j = E min(a_{j-1}, max(a_j, X))
        na = [F(1)]
        for j in range(1, k):
            na.append(sum(p*min(a[j-1], max(a[j], x)) for x, p in newlaw))
        a = na
    U = list(reversed(rows))
    A = sum(a); D = 1 + (prophet(k, U) if U else 0)
    assert A == vo[k], "A=V"
    assert D >= P, "D>=P"
    assert online(k, U+[T])[k] == A
    return A, D, P

rho = {2: 0.62693, 3: 0.685235}
for k in (2, 3):
    mn = 9; cnt = 0
    for trial in range(250):
        h = rng.randint(2, 6)
        lst = []
        for _ in range(h):
            law = rand_law(rng)
            if rng.random() < 0.3:   # heavy rare atom (tail proxy)
                big = rng.choice([100, 1000, 10**5])
                eps = F(1, rng.choice([50, 500, 10**4]))
                law = norm([(x, p*(1-eps)) for x, p in law] + [(big, eps)])
            lst.append(law)
        if prophet(k, lst) == 0: continue
        if h <= 4: assert prophet_brute(k, lst) == prophet_state(k, lst)
        r = ratio(k, lst)
        mn = min(mn, float(r)); cnt += 1
        assert r >= F(1, 2)
        assert float(r) > rho[k] - 1e-9, ("BELOW", k, lst, float(r))
        project(k, lst)
    print("k", k, "lists", cnt, "min V/P", mn, "rho", rho[k])
print("T1/T2 pass")
