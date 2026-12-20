"""Check the auxiliary claims (3) of proof.md Sec. 2 on the abstract graph game for small n, exactly."""
from functools import lru_cache
import cgt
from fractions import Fraction as F
def build(n, f, g, tailDA=False):
    spine = []; leaves = []  # spine entries: (name, colour); leaf: attached to spine index
    if f == 'D': spine.append('R')
    for b in range(n):
        if b: spine.append('R')
        if not (b == 0 and f == 'M'): spine.append('L')
        spine.append('L'); leaves.append(len(spine) - 1)
        if not (b == n - 1 and g == 'M'): spine.append('L')
    if g == 'D': spine.append('R')
    if tailDA: spine += ['R', 'L']
    col = list(spine) + ['R'] * len(leaves)
    adj = [set() for _ in col]
    for i in range(len(spine) - 1): adj[i].add(i + 1); adj[i + 1].add(i)
    for j, s in enumerate(leaves):
        e = len(spine) + j; adj[e].add(s); adj[s].add(e)
    return col, adj
def val(col, adj):
    @lru_cache(maxsize=None)
    def rec(alive):
        L = []; R = []
        for v in range(len(col)):
            if alive >> v & 1:
                nxt = alive & ~(1 << v)
                for u in adj[v]: nxt &= ~(1 << u)
                (L if col[v] == 'L' else R).append(rec(nxt))
        return cgt.canon(L, R)
    return rec((1 << len(col)) - 1)
def approx(g, r):  # g ≈ r : g - r is infinitesimal (between -1/2^k and 1/2^k for k=12)
    eps = cgt.number(F(1, 4096)); d = cgt.add(g, cgt.neg(cgt.number(r)))
    return cgt.le(d, eps) and not cgt.le(eps, d) and cgt.le(cgt.neg(eps), d) and not cgt.le(d, cgt.neg(eps))
def succ(g, r):  # g ⪰ r tested at t = r - 1/4096
    return cgt.le(cgt.number(r - F(1, 4096)), g) and not cgt.le(g, cgt.number(r - F(1, 4096)))
a = {'F': F(1, 2), 'M': F(0), 'D': F(0)}
bad = 0
for n in range(1, 5):
    P = val(*build(n, 'F', 'D')); ok = P == cgt.number(F(1, 2) - F(1, 2 ** (n + 1)))
    out = [f'n={n} P_n={cgt.show(P)} exact={ok}']
    for f in 'FM':
        for g in 'FM':
            G = val(*build(n, f, g)); t = approx(G, a[f] + a[g]); out.append(f'G({f},{g})={cgt.show(G)}≈{a[f]+a[g]}:{t}'); bad += not t
    U = val(*build(n, 'M', 'M')); Z = val(*build(n, 'M', 'D'))
    u = not cgt.le(U, cgt.ZERO); z = Z == cgt.ZERO; bad += (not u) + (not z) + (not ok)
    out.append(f'U not<=0:{u} Z=0:{z}')
    for f in 'FMD':
        Hh = val(*build(n, f, 'F', tailDA=True)); s = succ(Hh, a[f]); bad += not s
        out.append(f'H_{f}={cgt.show(Hh)}⪰{a[f]}:{s}')
    print(' | '.join(out), flush=True)
print('FAILURES', bad)
