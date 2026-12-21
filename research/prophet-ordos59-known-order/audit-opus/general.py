"""Direct general-law evaluator: independent offers with finite discrete laws, known order.
V = optimal online value with at most k picks (backward induction), P = E[sum of k largest].
Works in floats (for search) or Fractions (exact). Plus an aggressive k=2 search."""
import sys, itertools
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import minimize

def online(offers, k):
    # offers: list of [(value, prob), ...] chronological
    V = [0]*(k+1)
    for law in reversed(offers):
        V = [0] + [sum(p*max(x + V[j-1], V[j]) for x, p in law) for j in range(1, k+1)]
    return V[k]

def prophet(offers, k):
    # E top-k = int_0^inf E min(k, #{X_i > x}) dx, piecewise constant between support values
    vals = sorted(set(x for law in offers for x, _ in law) | {0})
    zero = vals[0]*0
    tot = zero
    for lo, hi in zip(vals[:-1], vals[1:]):
        dist = [1] + [0]*k
        for law in offers:
            p = sum(pp for x, pp in law if x > lo)
            nd = [d*(1-p) for d in dist]
            for c in range(k):
                nd[c+1] += dist[c]*p
            nd[k] += dist[k]*p
            dist = nd
        tot += (hi-lo)*sum(c*dist[c] for c in range(k+1))
    return tot

def brute_prophet(offers, k):
    tot = 0
    for combo in itertools.product(*offers):
        pr = 1
        for _, p in combo: pr *= p
        tot += pr*sum(sorted((x for x, _ in combo), reverse=True)[:k])
    return tot

def decode(x, n, s):
    x = x.reshape(n, s, 2)
    offers = []
    for i in range(n):
        vals = np.exp(np.clip(x[i, :, 0], -12, 12))
        w = np.exp(np.clip(x[i, :, 1], -12, 12)); pr = w/w.sum()
        offers.append(list(zip(vals, pr)))
    return offers

def ratio(x, n, s, k):
    off = decode(x, n, s)
    return online(off, k)/prophet(off, k)

def search(k, trials, seed):
    rng = np.random.default_rng(seed)
    best = (9, None)
    for t in range(trials):
        n = int(rng.integers(2, 6)); s = int(rng.integers(2, 5))
        x0 = np.empty((n, s, 2))
        x0[:, :, 0] = rng.normal(0, 3, (n, s))   # log values: includes huge/tiny
        x0[:, :, 1] = rng.normal(0, 3, (n, s))   # logits: includes rare atoms
        if rng.random() < 0.3:  # increasing scale (worst-order heuristic) + one rare big prize at the end
            x0[:, :, 0] += np.arange(n)[:, None]
            x0[-1, 0, 0] = 8; x0[-1, 0, 1] = -6
        res = minimize(ratio, x0.ravel(), args=(n, s, k), method='Nelder-Mead',
                       options={'maxiter': 4000, 'xatol': 1e-9, 'fatol': 1e-12})
        res = minimize(ratio, res.x, args=(n, s, k), method='L-BFGS-B')
        if res.fun < best[0]:
            best = (res.fun, (n, s, res.x))
    return best

def exact_of(x, n, s, k, den=10**6):
    off = decode(x, n, s)
    exact = []
    for law in off:
        ps = [Fr(int(round(p*den)), den) for _, p in law]
        ps[-1] = 1 - sum(ps[:-1])
        if ps[-1] < 0:
            return None
        exact.append([(Fr(int(round(v*den)), den), p) for (v, _), p in zip(law, ps)])
    return exact, online(exact, k), prophet(exact, k)

if __name__ == '__main__':
    k = int(sys.argv[1]); trials = int(sys.argv[2]); seed = int(sys.argv[3])
    # self-test of prophet formula against brute force
    rng = np.random.default_rng(0)
    for _ in range(20):
        off = [[(Fr(int(rng.integers(0, 9)), 3), Fr(1, 3)), (Fr(int(rng.integers(0, 9))), Fr(2, 3))] for _ in range(4)]
        assert prophet(off, k) == brute_prophet(off, k)
    best = search(k, trials, seed)
    val, (n, s, x) = best
    print('float best', val, 'n', n, 's', s)
    ex = exact_of(x, n, s, k)
    if ex:
        exact, V, P = ex
        print('exact rational instance:', [[(str(v), str(p)) for v, p in law] for law in exact])
        print('exact V/P =', float(V/P), 'V=', V, 'P=', P)
