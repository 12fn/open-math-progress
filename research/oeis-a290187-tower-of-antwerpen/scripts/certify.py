"""Computer-assisted part of the lower bound  a(n) >= 12*2^n - 8n - 10  (n >= 2).

Self-contained (uses only model.py and the type list); exact integer/rational arithmetic.
Steps (numbering as in proof.md):
  (C1) F_1: exact set-to-set distances for one size, by BFS on the 60 arrangements.
  (C2) L_m := Phi(L_{m-1}), L_1 = F_1, computed for m <= MB.  Check L_m = P(m) for 2 <= m <= MB,
       where P(m) is the table of closed forms  alpha*2^m + beta*m + gamma  (data/forms.txt).
  (C3) Induction step, for all m > MB at once:  Phi(P(m-1)) >= P(m) entrywise.  For each source type s
       a potential pi_s(v) = alpha_v*2^m + beta_v*m + gamma_v on the nodes of the decomposition graph is
       produced (fitted from three numerical shortest-path computations) and then VERIFIED symbolically:
       every edge inequality and every target inequality is a function f(m) = a*2^m + b*m + c that is
       shown to be >= 0 for all integers m >= MB+1 by an exact test.
Output: data/forms.txt, data/certificate.txt (summary), and "CERTIFICATE OK".
"""
import sys, heapq
from fractions import Fraction as Fr
from collections import deque
from model import *
from phi import read_types, top_decomp, tower_types

T = read_types("../data/types1.txt")
NAMES = [t[0] for t in T]
FIN = tower_types(T); ROD = {nm: tail - 2 for nm, p, tail in FIN}; FN = [t[0] for t in FIN]
DEC = {t[0]: top_decomp(t, T) for t in T}

# ---------- (C1) one size: BFS on 60 arrangements ----------
def members1(t):
    name, pre, tail = t
    if pre: return [pre[0]]
    return [A0] if tail == 0 else [AG] if tail == 1 else TOWER[tail - 2]
def F1():
    F = {}
    for s in T:
        dist = {a: 0 for a in members1(s)}; q = deque(dist)
        while q:
            a = q.popleft()
            for b in MV[a]:
                if b >= 0 and b not in dist: dist[b] = dist[a] + 1; q.append(b)
        assert len(dist) == 60
        for t in T: F[(s[0], t[0])] = min(dist[a] for a in members1(t))
    return F

# ---------- decomposition graph and Phi ----------
def sp(s, W):
    """shortest distances from the source nodes of type s; W = table for the lower level"""
    tops, low = DEC[s]
    dist = {}; pq = [(W[(low, nm)], a, nm) for a in tops for nm in FN]; heapq.heapify(pq)
    while pq:
        d, a, nm = heapq.heappop(pq)
        if (a, nm) in dist: continue
        dist[(a, nm)] = d; k = ROD[nm]
        for pi, (i, j) in enumerate(PAIRS):
            if i != k and j != k and MV[a][pi] >= 0 and (MV[a][pi], nm) not in dist:
                heapq.heappush(pq, (d + 1, MV[a][pi], nm))
        for nm2 in FN:
            if nm2 != nm and (a, nm2) not in dist: heapq.heappush(pq, (d + W[(nm, nm2)], a, nm2))
    return dist
def Phi(W):
    out = {}
    for s in NAMES:
        dist = sp(s, W); tops_s, low_s = DEC[s]
        for t in NAMES:
            tops_t, low_t = DEC[t]
            c = [dist[(a, nm)] + W[(nm, low_t)] for a in tops_t for nm in FN]
            if set(tops_s) & set(tops_t): c.append(W[(low_s, low_t)])
            out[(s, t)] = min(c)
    return out

# ---------- forms a*2^m + b*m + c ----------
def fit3(m0, y0, y1, y2):
    a = Fr((y2 - y1) - (y1 - y0), 2**m0); b = (y1 - y0) - a * 2**m0; c = y0 - a * 2**m0 - b * m0
    return (a, b, c)
def ev(f, m): return f[0] * 2**m + f[1] * m + f[2]
def add(f, g): return (f[0] + g[0], f[1] + g[1], f[2] + g[2])
def sub(f, g): return (f[0] - g[0], f[1] - g[1], f[2] - g[2])
def shift(f): return (f[0] / 2, f[1], f[2] - f[1])           # f(m-1) as a form in m
ONE = (Fr(0), Fr(0), Fr(1))
def nonneg_from(f, m0):
    """exact test that f(m) >= 0 for all integers m >= m0 (sufficient and, for a >= 0, necessary)"""
    a, b, c = f
    if a < 0: return False
    if a == 0:
        return b >= 0 and ev(f, m0) >= 0
    M = m0
    while a * 2**M + b < 0: M += 1          # f(m+1)-f(m) = a*2^m + b >= 0 for all m >= M
    return all(ev(f, m) >= 0 for m in range(m0, M + 1))

if __name__ == "__main__":
    MB = int(sys.argv[1]) if len(sys.argv) > 1 else 2      # base range 2..MB, induction step for m > MB
    MF = max(MB, 6) + 6
    L = {1: F1()}
    for m in range(2, MF + 1): L[m] = Phi(L[m - 1])
    # closed forms, fitted on m = MF-2..MF, then checked on the whole base range
    P = {key: fit3(MF - 2, L[MF - 2][key], L[MF - 1][key], L[MF][key]) for key in L[1]}
    bad = [(key, m) for key in P for m in range(2, MF + 1) if ev(P[key], m) != L[m][key]]
    print("(C2) L_m = P(m) for all %d entries and 2 <= m <= %d: %s" % (len(P), MF, "yes" if not bad else "NO %s" % bad[:5]))
    assert not bad
    assert P[("I", "G")] == (12, -8, -10)
    with open("../data/forms.txt", "w") as f:
        f.write("# P(m)[s,t] = alpha*2^m + beta*m + gamma   (valid for m >= 2)\n# s t alpha beta gamma\n")
        for (s, t), (a, b, c) in sorted(P.items()): f.write("%s %s %s %s %s\n" % (s, t, a, b, c))
    # (C3) symbolic induction step for m >= MB+1
    PS = {key: shift(P[key]) for key in P}                 # P(m-1) as forms in m
    nchk = 0; fails = []
    summary = []
    for s in NAMES:
        tops_s, low_s = DEC[s]
        d = [sp(s, L[m - 1]) for m in (MF - 2, MF - 1, MF)]
        pi = {v: fit3(MF - 2, d[0][v], d[1][v], d[2][v]) for v in d[0]}
        def chk(f, what):
            global nchk
            nchk += 1
            if not nonneg_from(f, MB + 1): fails.append((s, what, f))
        for a in range(60):
            for nm in FN:
                k = ROD[nm]; v = (a, nm)
                if a in tops_s: chk(sub(PS[(low_s, nm)], pi[v]), ("init", v))
                for p_, (i, j) in enumerate(PAIRS):
                    b = MV[a][p_]
                    if i != k and j != k and b >= 0: chk(sub(add(pi[v], ONE), pi[(b, nm)]), ("top", v, b))
                for nm2 in FN:
                    if nm2 != nm: chk(sub(add(pi[v], PS[(nm, nm2)]), pi[(a, nm2)]), ("lower", v, nm2))
        for t in NAMES:
            tops_t, low_t = DEC[t]
            for a in tops_t:
                for nm in FN: chk(sub(add(pi[(a, nm)], PS[(nm, low_t)]), P[(s, t)]), ("target", t, a, nm))
            if set(tops_s) & set(tops_t): chk(sub(PS[(low_s, low_t)], P[(s, t)]), ("direct", t))
        summary.append("%s: %d nodes" % (s, len(pi)))
    print("(C3) %d inequalities checked for all m >= %d; failures: %d" % (nchk, MB + 1, len(fails)))
    for f in fails[:10]: print("   FAIL", f)
    with open("../data/certificate.txt", "w") as f:
        f.write("base range 2..%d (checked numerically up to %d); induction step for m >= %d\n" % (MB, MF, MB + 1))
        f.write("inequalities checked: %d, failures: %d\n" % (nchk, len(fails)))
        f.write("P(I,G) = 12*2^m - 8*m - 10\n")
    if not fails: print("CERTIFICATE OK: L_m >= P(m) for all m >= 2; in particular a(n) >= 12*2^n - 8n - 10 for n >= 2")
    else: sys.exit(1)
