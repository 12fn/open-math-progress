"""Audit re-implementations of proof.md section 2 (uniform pencil), section 2 two-pencil, section 3 flags."""
import random, math, sys, time
from fastplane import build
from plane import graph, is_NL

def meet(P2L, L2P, a, b, side):
    """side='P': common line of points a,b; side='L': common point of lines a,b"""
    X = P2L if side == 'P' else L2P
    s = set(X[a]) & set(X[b]); assert len(s) == 1; return s.pop()

def pencil_half(P2L, L2P, V, t, m, rng, base):
    """colour POINTS so all LINES have distinct point-colour sets. returns dict point->colour"""
    n = len(P2L); q = len(P2L[0]) - 1
    pencil = list(P2L[V]); rng.shuffle(pencil)
    g = pencil[:t]; rest = pencil[t:]
    assert len(rest) <= 2 ** m
    offV = [l for l in range(n) if V not in L2P[l]]
    on_g = {}  # point -> row index
    for i, l in enumerate(g):
        for p in L2P[l]:
            if p != V: on_g[p] = i
    # reading positions for each off-V line
    reads = {l: [None] * t for l in offV}
    for l in offV:
        for p in L2P[l]:
            if p in on_g: reads[l][on_g[p]] = p
    for attempt in range(200):
        bit = {p: rng.randrange(2) for p in on_g}
        for i, l in enumerate(g):
            pts = [p for p in L2P[l] if p != V]
            if not any(bit[p] for p in pts):
                for p in pts: bit[p] = 1
        words = set()
        ok = True
        for l in offV:
            w = tuple(bit[p] for p in reads[l])
            if w in words: ok = False; break
            words.add(w)
        if ok: break
    else:
        return None
    col = {}
    for p, i in on_g.items():
        if bit[p]: col[p] = base + i
    col[V] = base + t + m
    for j, l in enumerate(rest):
        w = [(j >> b) & 1 for b in range(m)]
        free = [p for p in L2P[l] if p != V]
        for b in range(m):
            if w[b]: col[free[b]] = base + t + b
    for p in range(n):
        col.setdefault(p, base + t + m + 1)
    return col

def uniform(q, t=None, m=None, seed=1):
    P2L, L2P = build(q); n = len(P2L)
    m = m or math.ceil(math.log2(q + 1)); t = t or 4 * m + 1
    rng = random.Random(seed)
    pc = pencil_half(P2L, L2P, 0, t, m, rng, 0)
    lc = pencil_half(L2P, P2L, 0, t, m, rng, t + m + 2)
    if pc is None or lc is None: return None
    col = [pc[i] for i in range(n)] + [lc[j] for j in range(n)]
    ok, why = is_NL(graph(P2L, L2P), col)
    return ok, why, len(set(col)), t, m

def two_pencil(q, t=None, h=None, seed=1, tries=50):
    P2L, L2P = build(q); n = len(P2L)
    m = math.ceil(math.log2(q + 1))
    t = t or 3 * m + 1
    h = h if h is not None else math.ceil(math.log2(q - t))
    rng = random.Random(seed)
    adj = graph(P2L, L2P)
    for attempt in range(tries):
        V = rng.randrange(n); linf = rng.choice(P2L[V])
        axes = [l for l in P2L[V] if l != linf]; rng.shuffle(axes)
        cents = [p for p in L2P[linf] if p != V]; rng.shuffle(cents)
        g, ug = axes[:t], axes[t:]
        P, uP = cents[:t], cents[t:]
        pcol, lcol = {}, {}
        # test colours 0..t-1
        for i in range(t):
            for x in L2P[g[i]]:
                if x == V: continue
                l = meet(P2L, L2P, x, P[i], 'P')
                if rng.randrange(2): pcol[x] = i
                else: lcol[l] = i
        base = t
        # point codes on unselected V-lines: colours base..base+h-1
        for j, l in enumerate(ug):
            free = [x for x in L2P[l] if x != V]
            for b in range(h):
                if (j >> b) & 1: pcol[free[b]] = base + b
        base += h
        for j, p in enumerate(uP):
            free = [l for l in P2L[p] if l != linf]
            for b in range(h):
                if (j >> b) & 1: lcol[free[b]] = base + b
        base += h
        A, B, Fp1, Fp2, Fl1, Fl2 = range(base, base + 6)
        pcol[V] = A; lcol[linf] = B
        for x in L2P[linf]:
            if x != V: pcol[x] = Fp1
        for l in P2L[V]:
            if l != linf: lcol[l] = Fl1
        # remaining ordinary vertices: by test word, injectively Fp1/Fp2
        def tword_point(x):
            return frozenset(lcol[l] for l in P2L[x] if l in lcol and lcol[l] < t)
        def tword_line(l):
            return frozenset(pcol[x] for x in L2P[l] if x in pcol and pcol[x] < t)
        bad = False
        grp = {}
        for x in range(n):
            if x in pcol: continue
            w = tword_point(x); c = grp.get(w, 0)
            if c >= 2: bad = True; break
            pcol[x] = (Fp1, Fp2)[c]; grp[w] = c + 1
        if bad: continue
        grp = {}
        for l in range(n):
            if l in lcol: continue
            w = tword_line(l); c = grp.get(w, 0)
            if c >= 2: bad = True; break
            lcol[l] = (Fl1, Fl2)[c]; grp[w] = c + 1
        if bad: continue
        col = [pcol[i] for i in range(n)] + [lcol[j] for j in range(n)]
        ok, why = is_NL(adj, col)
        if ok: return True, attempt, len(set(col)), t, h
    return False, tries, None, t, h

def flags(q, t=None, u=None, seed=1, tries=30, strict=1):
    P2L, L2P = build(q); n = len(P2L)
    L = math.log2(n)
    u = u or math.ceil(math.sqrt(L / 2)); t = t or math.ceil(L) + 2 * u + 9
    rng = random.Random(seed)
    adj = graph(P2L, L2P)
    for attempt in range(tries):
        P = [rng.randrange(n) for _ in range(t)]
        g = [rng.choice(P2L[p]) for p in P]
        if len(set(P)) < t or len(set(g)) < t: continue
        # general position checks (both sides)
        def gp(Pt, side_inc, other):
            S = set(Pt)
            joins = {}
            for a in range(t):
                for b in range(a + 1, t):
                    J = meet(side_inc, other, Pt[a], Pt[b], 'P' if side_inc is P2L else 'L')
                    joins.setdefault(J, []).append((a, b))
            if any(len(v) > 1 for v in joins.values()): return False  # three collinear
            cnt = {}
            for J in joins:
                for x in other[J]:
                    if x not in S: cnt[x] = cnt.get(x, 0) + 1
            return max(cnt.values()) <= 2, joins, max(cnt.values())
        r1 = gp(P, P2L, L2P); r2 = gp(g, L2P, P2L)
        if strict and (not r1 or not r1[0] or not r2 or not r2[0]): continue
        if not r1 or not r2: continue
        joinsP, joinsG = r1[1], r2[1]
        mark_l, mark_p = {}, {}
        for i in range(t):
            excl = {g[i]} | {J for J, ab in joinsP.items() if i in ab[0]}
            for l in P2L[P[i]]:
                if l not in excl and rng.randrange(2): mark_l[l] = i
            excl = {P[i]} | {X for X, ab in joinsG.items() if i in ab[0]}
            for x in L2P[g[i]]:
                if x not in excl and rng.randrange(2): mark_p[x] = i
        pcol, lcol = dict(mark_p), dict(mark_l)
        bad = False
        for side, marks, cols, nb, omarks in ((0, mark_p, pcol, P2L, mark_l), (1, mark_l, lcol, L2P, mark_p)):
            grp = {}
            for v in range(n):
                if v in marks: continue
                w = frozenset(omarks[x] for x in nb[v] if x in omarks)
                c = grp.get(w, 0)
                if c >= u: bad = True; break
                cols[v] = t + side * u + c; grp[w] = c + 1
            if bad: break
        if bad: continue
        col = [pcol[i] for i in range(n)] + [lcol[j] for j in range(n)]
        ok, why = is_NL(adj, col)
        if ok: return True, attempt, len(set(col)), t, u, math.ceil(L) + 4 * math.ceil(math.sqrt(L / 2)) + 9
    return False, tries, None, t, u, None

if __name__ == '__main__':
    kind = sys.argv[1]; q = int(sys.argv[2]); extra = list(map(int, sys.argv[3:]))
    t0 = time.time()
    if kind == 'uniform': r = uniform(q, *extra)
    elif kind == 'two': r = two_pencil(q, *extra)
    else: r = flags(q, *extra)
    print(kind, q, extra, r, '%.1fs' % (time.time() - t0), flush=True)
