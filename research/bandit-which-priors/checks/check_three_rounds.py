"""Checks the certificates for Theorem E without using three_rounds.py. For each kind of game (1: gains, rest the smallest weight; 2: costs, rest the
largest) it walks through the tree of cuts, plays the last two rounds symbolically at every leaf, and verifies with fractions that
(value of starting with the better arm) - (value of starting with the other) is the stated nonnegative combination.
"p >= q" is accepted only if log p - log q is an explicit nonnegative rational combination of the inequalities on the path (Farkas).
Usage: check_three_rounds.py [folder with the two certificates]; default: the folder of this program."""
import sys, json, os, itertools
if sys.flags.optimize: sys.exit("refuses to run under python -O")
from fractions import Fraction as F
if len(sys.argv) > 2 or (len(sys.argv) == 2 and not os.path.isdir(sys.argv[1])): sys.exit("usage: check_three_rounds.py [folder with the two certificates]")
import numpy as np
from scipy.optimize import nnls
here = sys.argv[1] if len(sys.argv) == 2 else os.path.dirname(os.path.abspath(__file__)); sys.setrecursionlimit(10000)
def solve(cols, v):                                   # exact solution of sum x_i cols_i = v, columns independent; None if none
    n = len(cols); M = [[F(c[r]) for c in cols] + [F(v[r])] for r in range(5)]; row = 0
    for j in range(n):
        piv = next((r for r in range(row, 5) if M[r][j]), None)
        if piv is None: return None
        M[row], M[piv] = M[piv], M[row]; d = M[row][j]; M[row] = [x/d for x in M[row]]
        for r in range(5):
            if r != row and M[r][j]: e = M[r][j]; M[r] = [x-e*y for x, y in zip(M[r], M[row])]
        row += 1
    if any(M[r][n] for r in range(row, 5)): return None
    return [M[r][n] for r in range(n)]
farkas = 0
class Region:
    def __init__(s, H, known): s.H, s.known = H, dict(known)
    def nonneg(s, v):                                 # certified: v.z >= 0 on the region
        global farkas
        v = tuple(v)
        if not any(v): return True
        if v in s.known: return s.known[v]
        A = np.array(s.H, float).T; x, _ = nnls(A, np.array(v, float)); res = abs(A @ x - np.array(v, float)).max(); ok = False    # own residual: the one returned by nnls is not reliable
        if res < 1e-7:
            sup = [i for i in range(len(s.H)) if x[i] > 1e-9]; sol = solve([s.H[i] for i in sup], v)
            if sol is None or any(q < 0 for q in sol):    # degenerate support: search the small subsets
                sol = next((t for k in range(1, 6) for c in itertools.combinations(s.H, k) for t in [solve(c, v)] if t and all(q >= 0 for q in t)), None)
            assert sol, ("no exact multipliers", s.H, v)
            ok = True; farkas += 1
        s.known[v] = ok; return ok
    def child(s, h): return Region(s.H + [tuple(h)], {v: t for v, t in s.known.items() if t})
minus = lambda p, q: tuple(x-y for x, y in zip(p, q)); times = lambda p, q: tuple(x+y for x, y in zip(p, q))
unit = [tuple(int(i == j) for j in range(5)) for i in range(5)]; zero = (0,)*5
def rest(R, w, kind):                                 # arm that rests
    for i in range(3):
        if all(R.nonneg(minus(w[j], w[i]) if kind == 1 else minus(w[i], w[j])) for j in range(3)): return i
    raise AssertionError("order not decided at a leaf")
def total(R, w, first, kind):                         # arms 0 = a, 1 = b, 2 = common arm (weight 1); sum over the orders of the cards
    P = {}
    def gain(m): P[m] = P.get(m, 0) + 1
    for order in itertools.permutations(unit[2:]):
        z = list(w); gain(z[first]); z[first] = times(z[first], order[0]); r = rest(R, z, kind); played = [i for i in range(3) if i != r]
        for i, card in zip(played, order[1:]): gain(z[i]); z[i] = times(z[i], card)
        r = rest(R, z, kind)
        for i in range(3):
            if i != r: gain(z[i])
    return P
leaves = 0
def walk(node, R, kind):
    global leaves
    if "cut" in node:
        h = tuple(node["cut"]); assert len(h) == 5 and any(h)
        walk(node["yes"], R.child(h), kind); walk(node["no"], R.child(tuple(-x for x in h)), kind); return
    leaves += 1; w = (unit[0], unit[1], zero)
    good, other = total(R, w, 0, kind), total(R, w, 1, kind)
    if kind == 2: good, other = other, good           # costs: starting with b must cost at least as much as starting with a
    D = {m: F(good.get(m, 0) - other.get(m, 0)) for m in set(good) | set(other)}
    for q, term in node["leaf"]:
        q = F(q); assert q > 0
        pos = [tuple(m) for m, s in term if s == 1]; neg = [tuple(m) for m, s in term if s == -1]; assert len(pos)+len(neg) == len(term)
        if len(term) == 1: assert len(pos) == 1
        elif len(term) == 2: assert len(pos) == 1 and R.nonneg(minus(pos[0], neg[0])), "p >= q is not implied by the cuts"
        else:
            assert len(pos) == len(neg) == 2 and times(*pos) == times(*neg)
            assert any(all(R.nonneg(minus(p, n)) for n in neg) for p in pos), "p >= q, p >= r is not implied by the cuts"
        for m in pos: D[m] = D.get(m, F(0)) - q
        for m in neg: D[m] = D.get(m, F(0)) + q
    assert all(v == 0 for v in D.values()), "the combination is not the difference of the two values"
for kind in (1, 2):
    trees = json.load(open(os.path.join(here, "three_rounds_cert_%d.json" % kind))); assert len(trees) == 4
    ab = (1, -1, 0, 0, 0) if kind == 1 else (-1, 1, 0, 0, 0)       # a >= b for gains, a <= b for costs
    start = [[ab, (0, 0, -1, 1, 0), (0, 0, 0, -1, 1), (0, 0, 0, s1, 0), (s2, 0, 0, 0, 0)] for s1 in (1, -1) for s2 in (1, -1)]
    leaves = farkas = 0
    for H, t in zip(start, trees): walk(t, Region(H, {}), kind)
    print("game", kind, "leaves", leaves, "exact multipliers", farkas, flush=True)
    if len(sys.argv) == 1: assert (leaves, farkas) == {1: (2525, 79091), 2: (2525, 79177)}[kind], "counts"
print("pass")
