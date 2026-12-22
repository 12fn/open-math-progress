"""Symbolic P_M(q,c), P_U(q,c) for two-locus genotypes; positivity of 4 - F after shifting. Needs python-flint."""
import sys, pickle, time
from fractions import Fraction as Q
from math import lcm
from collections import defaultdict, Counter
import flint
from geno import target
ctx = flint.fmpz_mpoly_ctx.get(('q', 'c'), 'degrevlex'); q, c = ctx.gens(); one = ctx.constant(1); zero = ctx.constant(0)
class R:
    __slots__ = ('n', 'd')
    def __init__(s, n, d=one):
        if n == 0: s.n, s.d = zero, one
        else:
            g = n.gcd(d); s.n, s.d = n//g, d//g
    def __add__(a, b): return R(a.n*b.d+b.n*a.d, a.d*b.d)
    def __sub__(a, b): return R(a.n*b.d-b.n*a.d, a.d*b.d)
    def __mul__(a, b): return R(a.n*b.n, a.d*b.d)
    def __truediv__(a, b): return R(a.n*b.d, a.d*b.n)
def poly(p, extra=one):
    p = [Q(x) for x in p]; l = 1
    for x in p: l = lcm(l, x.denominator)
    s = zero
    for i, x in enumerate(p):
        if x: s += int(x*l)*c**i
    return R(s*extra, ctx.constant(l))
def add(a, b):
    n = max(len(a), len(b)); r = [(a[i] if i < len(a) else 0)+(b[i] if i < len(b) else 0) for i in range(n)]
    while r and r[-1] == 0: r.pop()
    return r
def sccs(ss, E):
    idx = {}; low = {}; st = []; on = set(); out = []
    sys.setrecursionlimit(10000)
    def go(v):
        idx[v] = low[v] = len(idx); st.append(v); on.add(v)
        for w in E[v]:
            if w not in idx: go(w); low[v] = min(low[v], low[w])
            elif w in on: low[v] = min(low[v], idx[w])
        if low[v] == idx[v]:
            c_ = []
            while True:
                w = st.pop(); on.discard(w); c_.append(w)
                if w == v: break
            out.append(c_)
    for v in ss:
        if v not in idx: go(v)
    return out[::-1]                       # sources first
def value(T, tg, verbose=True, var=None):
    """row-vector elimination: push the functional tg down to the empty state"""
    k_ = {s: T[s][0] for s in T}; E = {s: [h for h in T[s][1] if h] for s in T}
    w = defaultdict(lambda: R(zero))
    for g, a in tg.items(): w[g] = w[g]+R(ctx.constant(a))
    for S in sccs(list(T), E):
        S = [s for s in S]; t0 = time.time()
        if all(w[s].n == 0 for s in S): continue
        qk = q**k_[S[0]]; inS = set(S)
        # solve x_s - sum_t x_t q^k M[t][s] = w_s
        A_ = {s: {} for s in S}; b = {s: w[s] for s in S}
        for s in S: A_[s][s] = R(one)
        for t in S:
            for h, p in T[t][1].items():
                if h in inS: A_[h][t] = A_[h].get(t, R(zero))-poly(p, qk)
        left = set(S); order = []
        while left:
            s = min(left, key=lambda s: (len([h for h in A_[s] if h in left and A_[s][h].n != 0])*sum(1 for t in left if s in A_[t] and A_[t][s].n != 0), len(A_[s][s].n)))
            left.remove(s); order.append(s); piv = A_[s].pop(s)
            for h in A_[s]: A_[s][h] = A_[s][h]/piv
            b[s] = b[s]/piv
            for t in left:
                f = A_[t].pop(s, None)
                if f is None or f.n == 0: continue
                for h, x in A_[s].items(): A_[t][h] = A_[t].get(h, R(zero))-f*x
                b[t] = b[t]-f*b[s]
        x = {}
        for s in reversed(order):
            v = b[s]
            for h, y in A_[s].items(): v = v-y*x[h]
            x[s] = v
        for t in S:
            for h, p in T[t][1].items():
                if h not in inS: w[h] = w[h]+x[t]*poly(p, qk)
        if verbose: print('   scc order', k_[S[0]], 'size', len(S), 'terms', max(len(v.n) for v in x.values()), 'sec %.1f' % (time.time()-t0), flush=True)
    return w[()]
if __name__ == '__main__':
    T = pickle.load(open(sys.argv[1], 'rb')); P = {}
    for mode in 'UM':
        t = time.time(); s = value(T[mode], target(2))
        P[mode] = s; print(mode, 'num/den degrees (q,c)', s.n.degrees(), s.d.degrees(), 'sec %.1f' % (time.time()-t), flush=True)
    F = P['M']/P['U']; print('F degrees', F.n.degrees(), F.d.degrees())
    pickle.dump({k: (str(v.n), str(v.d)) for k, v in list(P.items())+[('F', F)]}, open(sys.argv[2], 'wb'))
