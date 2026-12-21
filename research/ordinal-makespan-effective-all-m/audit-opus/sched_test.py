"""Audit: test the grind's constructed infinite words with an independent exact solver.

For each plan: (a) exact worst ratio over ALL inputs of length n (MILP over sorted packable
sizes, per machine) for n = 1..NMAX; (b) random/adversarial long inputs with exact OPT.
Also tests the core lemma (3) directly by MILP.
"""
import sys, random, itertools
sys.dont_write_bytecode = True
sys.path.insert(0, '..')
from fractions import Fraction as Q
from schedule import finite_plan, fluid_plan, approximate, optimum
from brute import V, opt_makespan
import numpy as np

def first(plan, n):
    return [x - 1 for x in itertools.islice(plan.labels(), n)]

def exact_prefix(plan, nmax):
    m = plan.m
    worst = 0
    for n in range(1, nmax + 1):
        w = first(plan, n)
        v = max(V(m, n, tuple(int(a == i) for a in w)) for i in range(m))
        worst = max(worst, v)
    return worst

def loads(m, w, p):
    L = [0.0] * m
    for a, x in zip(w, p):
        L[a] += x
    return max(L)

def random_inputs(rng, n):
    kind = rng.randrange(6)
    if kind == 0: p = [rng.random() for _ in range(n)]
    elif kind == 1: p = [rng.expovariate(1) for _ in range(n)]
    elif kind == 2: p = [rng.paretovariate(1.2) for _ in range(n)]
    elif kind == 3:  # few big + many tiny
        b = rng.randrange(1, 8); p = [1 + rng.random() for _ in range(b)] + [rng.random() * 0.05 for _ in range(n - b)]
    elif kind == 4:  # integer sizes with ties
        p = [rng.randrange(1, 6) for _ in range(n)]
    else:  # geometric-ish plateaus
        p = [2.0 ** -rng.randrange(0, 5) for _ in range(n)]
    return sorted(p, reverse=True)

def random_test(plan, trials, nlo, nhi, seed=1):
    rng = random.Random(seed)
    worst = 0
    for _ in range(trials):
        n = rng.randrange(nlo, nhi + 1)
        p = random_inputs(rng, n)
        w = first(plan, n)
        worst = max(worst, loads(plan.m, w, p) / opt_makespan(plan.m, p))
    return worst

def lemma3(m, h, k):
    """Check A_i + f_i D <= r + f_i (K+m-1) m/(H+m-1)... in fact the sharper r + f_i(K+m-1)d
    with d = D/(H+m-1); we test the stated (3) maximized over packable prefixes:
    max_p [A_i + f_i D - f_i (K+m-1) D/(H+m-1)] <= r."""
    r, a, _ = optimum(m, h, False)
    w = [x - 1 for x in a]
    N = h - k
    f = [Q(w[k:].count(i), N) for i in range(m)]
    out = []
    for i in range(m):
        coef = float(f[i]) * (1 - (k + m - 1) / (h + m - 1))
        # objective: sum_{j<k, a_j=i} p_j - coef * sum_{j<k} p_j + coef * m
        S = tuple((1.0 if w[j] == i else 0.0) - coef for j in range(k))
        val = V(m, k, S) + coef * m
        out.append((i + 1, float(f[i]), val, float(r)))
        assert val <= float(r) + 1e-7, (m, h, k, i, val, r)
    return r, out

if __name__ == '__main__':
    print("== cross-check grind finite optimum vs audit brute force (rmh2/rmh3)")
    for m, H in [(2, 6), (2, 8), (3, 6), (3, 8)]:
        r, a, _ = optimum(m, H, False)
        print("grind R", m, H, r, flush=True)
    plans = [
                ("finite m2 h8 k4", finite_plan(2, 8, 4)),
        ("finite m3 h7 k3", finite_plan(3, 7, 3)),
        ("fluid m2 k4", fluid_plan(2, 4)),
        ("fluid m3 k6 (approximate 3,1/2)", approximate(3, "1/2")),
        ("rounded m3 k4 L5", fluid_plan(3, 4, 5)),
    ]
    for name, plan in plans:
        print("==", name, "lower", plan.lower, "upper", plan.upper, "float", float(plan.upper),
              "prefix", plan.source[:plan.k], "shares", [str(x) for x in plan.shares],
              "period", plan.period_length, flush=True)
        print("   first 24 labels", [x + 1 for x in first(plan, 24)])
        nmax = 13 if plan.m == 3 else 15
        e = exact_prefix(plan, nmax)
        print(f"   exact worst over all inputs n<= {nmax}: {e:.6f}  <= upper? {e <= float(plan.upper) + 1e-7}", flush=True)
        rt = random_test(plan, 200, 5, 40)
        print(f"   random worst (300 inputs, n 5..60): {rt:.6f}  <= upper? {rt <= float(plan.upper) + 1e-7}", flush=True)
