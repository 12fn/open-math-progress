"""Independent exact DP (audit-opus). Fractions only for certified checks.
Laws: list of (value, prob) pairs. Lists: chronological."""
from fractions import Fraction as F
from itertools import product
import random

def norm(law):
    d = {}
    for x, p in law:
        if p: d[F(x)] = d.get(F(x), F(0)) + F(p)
    assert sum(d.values()) == 1
    return sorted(d.items())

def online(k, lst):
    """Bellman: value with j places, via explicit take/skip max."""
    v = [F(0)]*(k+1)
    for law in reversed(lst):
        nv = [F(0)]
        for j in range(1, k+1):
            nv.append(sum(p*max(v[j], x+v[j-1]) for x, p in law))
        v = nv
    return v

def prophet_brute(k, lst):
    tot = F(0)
    for combo in product(*lst):
        pr = F(1); xs = []
        for x, p in combo: pr *= p; xs.append(x)
        xs.sort(reverse=True)
        tot += pr*sum(xs[:k])
    return tot

def prophet_state(k, lst):
    """DP over sorted top-k tuple (different method from layer counts)."""
    st = {(): F(1)}
    for law in lst:
        ns = {}
        for s, pr in st.items():
            for x, p in law:
                t = tuple(sorted(s+(x,), reverse=True)[:k])
                ns[t] = ns.get(t, F(0)) + pr*p
        st = ns
    return sum(pr*sum(s) for s, pr in st.items())

def prophet(k, lst):
    n = 1
    for l in lst: n *= len(l)
    return prophet_brute(k, lst) if n <= 4000 else prophet_state(k, lst)

def ratio(k, lst):
    return online(k, lst)[k]/prophet(k, lst)

def rand_law(rng, smin=3, smax=5, vmax=20, den=12):
    s = rng.randint(smin, smax)
    vals = rng.sample(range(0, vmax+1), s)
    w = [rng.randint(1, den) for _ in range(s)]
    W = sum(w)
    return norm([(F(v), F(wi, W)) for v, wi in zip(vals, w)])
