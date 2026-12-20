"""Independent recursion for pinned independent-set counts on the d-dim Sierpinski gasket.
w_{n+1}(S) = sum over junction graphs T on the N corner labels of prod_i w_n(|S cap {i}| + deg_T(i)),
using that w_n(S) depends only on |S| (verified separately by brute force on actual graphs).
Graph sum computed by a vertex-elimination DP over multisets of (class, partial degree)."""
from functools import lru_cache
from math import comb
import itertools

def graph_sum(N, k, h, P=None):
    """sum_{T graph on N labeled vertices} prod_i h(b_i + deg_T(i)), b_i=1 for k vertices, else 0.
    h: list indexed 0..N (callable values: numbers supporting + and *)."""
    # state: tuple of counts cnt[(b,p)] for remaining vertices, encoded as sorted tuple of ((b,p),cnt)
    @lru_cache(maxsize=None)
    def F(state):
        if not state: return 1 if P is None else (1 << P)
        items = list(state)
        (b0, p0), c0 = items[0]
        rest = []
        if c0 > 1: rest.append(((b0, p0), c0 - 1))
        rest.extend(items[1:])
        groups = rest
        total = 0
        ranges = [range(c + 1) for (_, c) in groups]
        for xs in itertools.product(*ranges):
            mult = 1
            new = {}
            for ((b, p), c), x in zip(groups, xs):
                mult *= comb(c, x)
                if c - x: new[(b, p)] = new.get((b, p), 0) + c - x
                if x: new[(b, p + 1)] = new.get((b, p + 1), 0) + x
            deg = p0 + sum(xs)
            if P is None:
                total = total + mult * h[b0 + deg] * F(tuple(sorted(new.items())))
            else:
                total = total + ((mult * h[b0 + deg] * F(tuple(sorted(new.items())))) >> P)
        return total
    init = []
    if k: init.append(((1, 0), k))
    if N - k: init.append(((0, 0), N - k))
    return F(tuple(sorted(init)))

def stage_one(N):
    # stage 0: complete graph K_N: w0(j) = 1 if j<=1 else 0 (pattern of exactly j occupied corners)
    return [1, 1] + [0] * (N - 1)

def step(N, w):
    return [graph_sum(N, k, w) for k in range(N + 1)]

def exact_stages(d, M):
    N = d + 1
    w = stage_one(N)
    out = [w]
    for m in range(M):
        w = step(N, w)
        out.append(w)
    return out
