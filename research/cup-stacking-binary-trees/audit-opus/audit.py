#!/usr/bin/env python3
"""Independent audit checker for the cup-stacking root proof (proof.md).
Written from the rules and from proof.md only; does not import checker.py.

Rules (MathOverflow 370694; Fay-Hurlbert-Tennant arXiv:2310.06192 Sec. 1):
  one cup per vertex initially; a move takes ALL cups of u (k >= 1 of them) onto v,
  legal iff v != u, v has >= 1 cup, and dist(u, v) == k.

Usage:
  python3 audit.py direct          replay certs/direct_h*.json (BFS distances on an explicit tree)
  python3 audit.py allv            replay certs_allv/*.json (Theorem B)
  python3 audit.py brute           exhaustive T_0..T_3 solvable depths
  python3 audit.py certs           re-verify shave certs (Def 3.1), states, mix certs (Def 4.3), chain, goodness
  python3 audit.py asym            re-derive (N1)-(N7) from proof.md Sec. 7 in exact rationals
  python3 audit.py expandmix F...  expand mix certs with an own implementation of Lemma 3.2 / Lemma M and replay
"""
import sys, json, glob, os
from fractions import Fraction as Fr
from collections import deque, Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)

# ---------------------------------------------------------------- trees
def tree_edges(h):
    """explicit edge list of T_h, vertices numbered level by level 1..2^(h+1)-1 (left-to-right)."""
    E = []
    nxt = 2
    level = [1]
    for _ in range(h):
        new = []
        for p in level:
            for _ in range(2):
                E.append((p, nxt)); new.append(nxt); nxt += 1
        level = new
    return E, nxt - 1

def bfs_dist_matrix(h):
    E, n = tree_edges(h)
    adj = defaultdict(list)
    for a, b in E: adj[a].append(b); adj[b].append(a)
    D = {}
    for s in range(1, n + 1):
        d = {s: 0}; q = deque([s])
        while q:
            x = q.popleft()
            for y in adj[x]:
                if y not in d: d[y] = d[x] + 1; q.append(y)
        D[s] = d
    return D, n

def pdist(u, v):
    """distance via common binary prefix (heap labels): depth = bitlen-1."""
    bu, bv = bin(u)[2:], bin(v)[2:]
    c = 0
    while c < len(bu) and c < len(bv) and bu[c] == bv[c]: c += 1
    return (len(bu) - c) + (len(bv) - c)

def selftest_dist():
    # the BFS tree numbering (level order, children appended left to right) coincides with heap numbering
    for h in range(0, 8):
        D, n = bfs_dist_matrix(h)
        for u in range(1, n + 1):
            for v in range(1, n + 1):
                assert D[u][v] == pdist(u, v), (h, u, v)
    return True

class Board:
    def __init__(self, verts, distfn):
        self.C = {v: 1 for v in verts}; self.dist = distfn; self.nmoves = 0
    def move(self, u, v):
        k = self.C.get(u, 0)
        if u == v: raise ValueError(f"self move {u}")
        if k < 1: raise ValueError(f"empty source {u}")
        if self.C.get(v, 0) < 1: raise ValueError(f"empty target {v}")
        if self.dist(u, v) != k: raise ValueError(f"{u}->{v}: size {k}, dist {self.dist(u, v)}")
        self.C[v] += k; self.C[u] = 0; self.nmoves += 1

# ---------------------------------------------------------------- replays of explicit solutions
def replay_full(h, moves, target):
    D, n = bfs_dist_matrix(h)
    B = Board(range(1, n + 1), lambda a, b: D[a][b])
    for u, v in moves: B.move(u, v)
    ok = B.C[target] == n and all(c == 0 for x, c in B.C.items() if x != target)
    return ok, B.nmoves

def cmd_direct():
    res = []
    for f in sorted(glob.glob(os.path.join(ROOT, 'certs/direct_h*.json'))):
        c = json.load(open(f)); ok, nm = replay_full(c['h'], c['moves'], 1)
        res.append((c['h'], ok, nm)); print(f"direct T_{c['h']}: root reached={ok}, {nm} moves")
    return res

def cmd_allv():
    got = defaultdict(list)
    for f in sorted(glob.glob(os.path.join(ROOT, 'certs_allv/h*_t*.json'))):
        c = json.load(open(f)); h, t = c['h'], c['t']
        ok, nm = replay_full(h, c['moves'], 2 ** t)
        assert ok, f; got[h].append(t)
        print(f"allv T_{h} target depth {t} (vertex {2**t}): OK, {nm} moves")
    for h in sorted(got): print(f"T_{h}: depths {sorted(got[h])}", "ALL" if sorted(got[h]) == list(range(h + 1)) else "")

def cmd_brute():
    for h in range(0, 4):
        D, n = bfs_dist_matrix(h)
        start = (1,) * n
        seen = {start}; stack = [start]; good = set()
        while stack:
            s = stack.pop()
            for u in range(n):
                k = s[u]
                if not k: continue
                if k == n: good.add(u + 1)
                for v in range(n):
                    if v != u and s[v] and D[u + 1][v + 1] == k:
                        t = list(s); t[v] += k; t[u] = 0; t = tuple(t)
                        if t not in seen: seen.add(t); stack.append(t)
        depths = sorted({x.bit_length() - 1 for x in good})
        print(f"T_{h}: solvable vertices {sorted(good)} -> depths {depths}; {len(seen)} positions")

# ---------------------------------------------------------------- certificate semantics (Def 3.1, 4.3)
def block_moves_population(K, moves):
    """replay moves in T_K alone (BFS distances); return Counter of (size, height)."""
    D, n = bfs_dist_matrix(K)
    B = Board(range(1, n + 1), lambda a, b: D[a][b])
    for u, v in moves:
        assert 1 <= u <= n and 1 <= v <= n
        B.move(u, v)
    return Counter((c, K - (x.bit_length() - 1)) for x, c in B.C.items() if c)

def verify_shave(cert):
    """Definition 3.1, exactly as written. Returns X_Lmax as a Counter."""
    h, K, L0, L1, Lmax = cert['h'], cert['K'], cert['L0'], cert['L1'], cert['Lmax']
    assert 0 <= K < h and K < L0 <= Lmax <= h
    X = Counter(); tot = 0
    for pop, c, M in cert['base']:
        assert c >= 1
        P = block_moves_population(K, M)
        assert P == Counter(tuple(t) for t in pop), "base option population mismatch"
        for t, m in P.items(): X[t] += c * m
        tot += c
    assert tot == 2 ** (L0 - K)
    steps = defaultdict(list)
    for L, (b, j), i, k, u in cert['steps']:
        assert L0 < L <= Lmax and 0 <= i <= K and 0 <= j <= K and k >= 1 and u >= 1
        steps[L].append((b, j, i, k, u))
    for L in range(L0 + 1, Lmax + 1):
        unit = 2 ** max(0, L - 1 - L1)
        used = Counter(); made = Counter()
        for b, j, i, k, u in steps[L]:
            a = 2 * L - i - j; assert a >= 1
            n = u * unit
            used[(b, j)] += n; used[(a, i)] += k * n; made[(b + k * a, j)] += n
        for t, m in used.items(): assert m <= X[t], f"level {L}: overuse of {t}"
        Y = Counter()
        for t in set(X) | set(made):
            v = X[t] - used[t] + made[t]
            assert v >= 0
            if v: Y[t] = 2 * v
        X = Y
        assert sum(a * m for (a, j), m in X.items()) == (2 ** (K + 1) - 1) * 2 ** (L - K)
    for (a, j), m in X.items(): assert a + j == h, "object of wrong weight"
    return X

def state_of(cert):
    X = verify_shave(cert); assert cert['K'] == 3
    n = [0] * 4
    for (a, j), m in X.items(): n[j] = m
    return (cert['h'], cert['Lmax'], tuple(n))

def verify_mix(cert, states):
    """Definition 4.3 as written; returns output state (h, top, n)."""
    h, v0, d, l, N, top = (int(cert[k]) for k in ('h', 'v0', 'd', 'lev', 'N', 'top'))
    assert v0 >= 4 and l >= 3 and N >= 0
    L0 = l + N
    assert h == 2 * v0 + d                                     # 1
    comps = []
    for s, lc, nv, t in cert['classes']:
        s, lc, t = int(s), int(lc), int(t); nv = tuple(int(z) for z in nv)
        assert s >= 0 and t >= 1 and lc <= l and (v0 + s, lc, nv) in states   # 2
        comps.append((s, lc, nv, t))
    assert sum(t for *_, t in comps) == 2 ** N
    use = Counter(); F = [0] * 4
    for c, i, c2, j, x in cert['pairs']:
        c, i, c2, j, x = int(c), int(i), int(c2), int(j), int(x)
        assert x >= 1 and 0 <= i <= 3 and 0 <= j <= 3
        sc, sc2 = comps[c][0], comps[c2][0]
        assert i == sc + sc2 - d and (v0 + sc + j) % 2 == 0 and v0 + sc - i >= 1        # 3
        lam = (v0 + sc + j) // 2
        assert L0 + 1 <= lam <= top
        use[(c, i)] += x; use[(c2, j)] += x; F[j] += x
    for ci, (s, lc, nv, t) in enumerate(comps):                  # 4
        for q in range(4): assert use[(ci, q)] == t * 2 ** (l - lc) * nv[q], "not every object used exactly once"
    assert top <= h                                              # 5
    n = tuple(f * 2 ** (top - L0) for f in F)
    assert n == tuple(int(z) for z in cert['vec']), "claimed output differs"
    # Fact (i) as a consistency check
    assert sum(n[j] * (h - j) for j in range(4)) == 15 * 2 ** (top - 3)
    return (h, top, n)

def load_all(verbose=True):
    shave = {}
    for f in glob.glob(os.path.join(ROOT, 'certs/shave_h*_K*.json')):
        c = json.load(open(f)); verify_shave(c); shave.setdefault(c['h'], []).append(c['K'])
    states = {}; src = {}
    for f in sorted(glob.glob(os.path.join(ROOT, 'certs_state/*.json'))):
        c = json.load(open(f)); k = state_of(c); states[k] = f; src[k] = ('shave', c)
    nb = len(states)
    mixes = [json.load(open(f)) | {'_f': f} for f in glob.glob(os.path.join(ROOT, 'mixc/*.json'))]
    mixes.sort(key=lambda c: int(c['h']))
    for c in mixes:
        # strict well-foundedness: every component weight < h (so verified earlier in h order)
        assert all(int(c['v0']) + int(q[0]) < int(c['h']) for q in c['classes'])
        k = verify_mix(c, states); states[k] = c['_f']; src[k] = ('mix', c)
    if verbose: print(f"shave certs: {sum(map(len, shave.values()))}; base states: {nb}; mix certs: {len(mixes)}")
    return shave, states, src

def cmd_certs():
    shave, states, src = load_all()
    solved = {0}
    for f in glob.glob(os.path.join(ROOT, 'certs/direct_h*.json')):
        c = json.load(open(f)); ok, _ = replay_full(c['h'], c['moves'], 1); assert ok; solved.add(c['h'])
    bestlev = {}
    for (v, l, n) in states:
        if l <= v: bestlev[v] = min(bestlev.get(v, 10 ** 9), l)
    how = {}
    for h in range(1, 2021):
        if h in solved: continue
        for K in sorted(shave.get(h, [])):
            if h - K - 1 in solved and h - K - 1 != 2: solved.add(h); how[h] = f'shave K={K}'; break
        else:
            if h in bestlev and h - 4 in solved and h - 4 != 2: solved.add(h); how[h] = 'state'
    miss = [h for h in range(0, 2021) if h not in solved]
    print("chain: unsolved h in [0,2020]:", miss)
    print("chain method counts:", Counter(how.values()))
    eps = Fr(1, 5000)
    worst = Fr(0); bad = []
    for v in range(1000, 2008):
        best = None
        for (vv, l, n) in states:
            if vv != v or 4 * l > v + 16: continue
            tot = sum(n); dev = max(abs(Fr(x, tot) - Fr(1, 4)) for x in n)
            if best is None or dev < best: best = dev
        if best is None or best > eps: bad.append(v)
        else: worst = max(worst, best)
    print(f"good states in [1000,2007]: missing {bad[:10]} ({len(bad)}); worst best-deviation {float(worst):.4e} (eps {float(eps):.1e})")
    return states

# ---------------------------------------------------------------- Step Theorem hypotheses, from proof.md Sec. 7
TABLE = {0: (4, 6, (1, 2, 4, 4, 3, 2), (0, -1, 1, 0, 0, 0), (0, 0, -1, 0, 0, 1)),
         1: (1, 4, (5, 5, 3, 3), (-1, 1, 0, 0), (0, -1, 0, 1)),
         2: (2, 4, (3, 3, 5, 5), (-1, 0, 1, 0), (0, 0, -1, 1)),
         3: (3, 6, (2, 3, 4, 4, 2, 1), (0, 0, -1, 0, 1, 0), (0, 0, -1, 1, 0, 0))}

def asym_case(r, data, eps, V, N, report):
    d, m, th16, u, w = TABLE[r]
    cs = data['cases'][str(r)]
    assert cs['d'] == d and cs['m'] == m and tuple(cs['theta16']) == th16 and tuple(cs['u']) == u and tuple(cs['w']) == w, "asym.json differs from proof table"
    assert all(isinstance(z, int) for z in cs['u'] + cs['w'] + cs['theta16'])
    assert d % 4 == r % 4
    th = [Fr(t, 16) for t in th16]
    E = [(c, c + c2 - d, c2, j) for c in range(m) for c2 in range(m) for j in range(4)
         if 0 <= c + c2 - d <= 3 and j % 2 == c % 2]
    nE = len(E); nodes = [(c, k) for c in range(m) for k in range(4)]; P = len(nodes)
    idx = {nd: a for a, nd in enumerate(nodes)}
    A = [[0] * nE for _ in range(P)]; B = [[0] * nE for _ in range(4)]
    for e, (c, i, c2, j) in enumerate(E):
        A[idx[(c, i)]][e] += 1; A[idx[(c2, j)]][e] += 1; B[j][e] += 1
    Cm = A + [B[0]]
    R = [[Fr(z) for z in row] for row in cs['R']]
    assert len(R) == nE and all(len(row) == P + 1 for row in R)
    # (N1)
    for a in range(P + 1):
        for b in range(P + 1):
            assert sum(Cm[a][e] * R[e][b] for e in range(nE)) == (a == b), "N1"
    beta = P
    rho = [[[R[e][idx[(c, k)]] + R[e][beta] / 8 for k in range(4)] for c in range(m)] for e in range(nE)]
    BR = [[sum(B[j][e] * R[e][b] for e in range(nE)) for b in range(P + 1)] for j in range(4)]
    Dm = [[[BR[j][idx[(c, k)]] + BR[j][beta] / 8 - Fr(1, 8) for k in range(4)] for c in range(m)] for j in range(4)]
    s1 = lambda z: sum(z); nrm = lambda z: sum(abs(t) for t in z)
    # (N2)
    assert all(z == 0 for c in range(m) for z in Dm[0][c]), "N2a"
    for j in (1, 2, 3): assert sum(th[c] * s1(Dm[j][c]) for c in range(m)) == 0, "N2b"
    gamma = (Fr(7, 2) + 6 * eps) / (V - 2)
    eta = (1 + gamma) * eps + gamma / 4
    M0 = [[sum(u[c] * s1(Dm[j][c]) for c in range(m)) / 4, sum(w[c] * s1(Dm[j][c]) for c in range(m)) / 4] for j in (2, 3)]
    dM = eta * max(sum((abs(u[c]) + abs(w[c])) * nrm(Dm[j][c]) for c in range(m)) for j in (2, 3))
    det = M0[0][0] * M0[1][1] - M0[0][1] * M0[1][0]
    assert det != 0, "N3 det"
    Minv = [[M0[1][1] / det, -M0[0][1] / det], [-M0[1][0] / det, M0[0][0] / det]]
    nMinv = max(abs(row[0]) + abs(row[1]) for row in Minv)
    assert nMinv * dM < 1, "N3"
    mu = nMinv / (1 - nMinv * dM)
    astar = mu * eta * max(sum(th[c] * nrm(Dm[j][c]) for c in range(m)) for j in (2, 3))
    zeta = [(abs(u[c]) + abs(w[c])) * (astar + Fr(1, 2 ** N)) for c in range(m)]
    kM = max(abs(row[0]) + abs(row[1]) for row in M0) + dM
    # (N4)
    assert all(th[c] - zeta[c] > 0 for c in range(m)) and sum(th) == 1 and sum(u) == 0 and sum(w) == 0, "N4"
    # (N5)
    worst = None; worst_e = None
    for e in range(nE):
        tot = Fr(0)
        for c in range(m):
            lo = s1(rho[e][c]) / 4 - eta * nrm(rho[e][c])
            tot += (th[c] - zeta[c]) * lo if lo >= 0 else (th[c] + zeta[c]) * lo
        assert tot >= 0, ("N5", r, e)
        if worst is None or tot < worst: worst, worst_e = tot, E[e]
    # nominal pairing (g = 1/4, theta = theta0): x_e = sum_c theta0_c rho.1/4
    nominal = [sum(th[c] * s1(rho[e][c]) / 4 for c in range(m)) for e in range(nE)]
    # (N6)
    lhs6 = 4 * kM * Fr(1, 2 ** N) / (1 - 4 * eta) + Fr(4 * nE) / (2 ** N * (1 - Fr(3, V)) * (1 - 4 * eta))
    assert lhs6 <= eps, "N6"
    # (N7)
    assert V >= 4 * N + 25 and N >= 5 and 6 * eps <= Fr(1, 2) and 2 * (m + 2) - d <= 16, "N7"
    report.append(dict(r=r, nE=nE, eta=float(eta), astar=float(astar), zeta=[float(z) for z in zeta],
                       N5min=float(worst), N5edge=worst_e, nominal_min=float(min(nominal)), N6=float(lhs6),
                       nMinv_dM=float(nMinv * dM), kM=float(kM)))
    return dict(E=E, R=R, A=A, B=B, Dm=Dm, rho=rho, th16=th16, u=u, w=w, d=d, m=m, idx=idx, M0=M0)

def cmd_asym():
    data = json.load(open(os.path.join(ROOT, 'asym.json')))
    eps = Fr(data['eps']); V = int(data['V']); N = int(data['N'])
    assert eps == Fr(1, 5000) and V == 1000 and N == 20
    rep = []
    for r in range(4): asym_case(r, data, eps, V, N, rep)
    for x in rep: print(x)
    return rep

# ---------------------------------------------------------------- own expansion of Lemma 3.2(a) / Lemma M
class Big:
    """bottom-4-layer board of T_top using an array; distances by binary prefix."""
    def __init__(self, top):
        self.top = top; self.lo = 2 ** (top - 3); self.hi = 2 ** (top + 1)
        import array
        self.C = array.array('i', [1]) * (self.hi - self.lo)
        self.n = 0
    def height(self, v): return self.top - (v.bit_length() - 1)
    def move(self, u, v):
        lo = self.lo
        assert self.lo <= u < self.hi and self.lo <= v < self.hi, "move outside bottom 4 layers"
        k = self.C[u - lo]
        if u == v or k < 1 or self.C[v - lo] < 1: raise ValueError(f"illegal {u}->{v} k={k} tgt={self.C[v-lo]}")
        if pdist(u, v) != k: raise ValueError(f"{u}->{v}: size {k} dist {pdist(u, v)}")
        self.C[v - lo] += k; self.C[u - lo] = 0; self.n += 1

def sub(x, root):
    """vertex x of T rooted at 1 mapped into subtree rooted at `root`."""
    dx = x.bit_length() - 1
    return (root << dx) | (x - (1 << dx))

def realize_shave(cert, root, board):
    """Lemma 3.2 proof, Claim(L): returns dict type(a,j) -> list of vertices, playing moves on board."""
    K, L0, L1, Lmax = cert['K'], cert['L0'], cert['L1'], cert['Lmax']
    options = []
    for pop, c, M in cert['base']: options += [M] * c
    assert len(options) == 2 ** (L0 - K)
    steps = defaultdict(list)
    for L, (b, j), i, k, u in cert['steps']: steps[L].append((b, j, i, k, u))
    def claim(s, L):
        if L == L0:
            pool = defaultdict(list)
            first = s << (L0 - K)
            for t, M in enumerate(options):          # block t gets option t (exactly c_t blocks per option)
                br = first + t
                for a, b in M: board.move(sub(a, br), sub(b, br))
                own = Counter()
                for x in range(1, 16 if K == 3 else 2 ** (K + 1)):
                    vx = sub(x, br); cnt = board.C[vx - board.lo]
                    if cnt: pool[(cnt, board.height(vx))].append(vx)
            return pool
        P1 = claim(2 * s, L - 1); P2 = claim(2 * s + 1, L - 1)
        unit = 2 ** max(0, L - 1 - L1)
        newly = []
        for b, j, i, k, u in steps[L]:
            a = 2 * L - i - j; n = u * unit
            for S, T in ((P1, P2), (P2, P1)):
                for _ in range(n):
                    rcv = T[(b, j)].pop()
                    for _ in range(k): board.move(S[(a, i)].pop(), rcv)
                    newly.append((T, (b + k * a, j), rcv))
        for T, t, v in newly: T[t].append(v)
        for t, lst in P2.items(): P1[t].extend(lst)
        return P1
    pool = claim(root, Lmax)
    out = {}
    for (a, j), lst in pool.items():
        if lst:
            assert a + j == cert['h'] and board.C[lst[0] - board.lo] == a
            out.setdefault(j, []).extend(lst)
    return out

def realize(key, src, root, board):
    kind, cert = src[key]
    if kind == 'shave': return realize_shave(cert, root, board)
    v0, d, l, N, top = (int(cert[k]) for k in ('v0', 'd', 'lev', 'N', 'top'))
    L0 = l + N
    comps = [(int(s), int(lc), tuple(int(z) for z in nv), int(t)) for s, lc, nv, t in cert['classes']]
    pairs = [(int(c), int(i), int(c2), int(j), int(x)) for c, i, c2, j, x in cert['pairs']]
    lam = [(v0 + comps[c][0] + j) // 2 for c, i, c2, j, x in pairs]
    def leaf(q):
        labels = defaultdict(list); nxt = q << N
        for ci, (s, lc, nv, t) in enumerate(comps):
            for _ in range(t):
                r = nxt; nxt += 1
                for rr in range(r << (l - lc), (r + 1) << (l - lc)):
                    got = realize((v0 + s, lc, nv), src, rr, board)
                    for j, lst in got.items(): labels[(ci, j)].extend(lst)
        assert nxt == (q + 1) << N
        roles = []
        for (c, i, c2, j, x) in pairs:
            mv = [labels[(c, i)].pop() for _ in range(x)]
            rc = [labels[(c2, j)].pop() for _ in range(x)]
            roles.append((mv, rc))
        assert all(not v for v in labels.values()), "some object got no role"
        return roles
    res = defaultdict(list)
    def up(s, L):
        if L == L0: return leaf(s)
        R1 = up(2 * s, L - 1); R2 = up(2 * s + 1, L - 1)
        out = []
        for p, (c, i, c2, j, x) in enumerate(pairs):
            if lam[p] == L:
                for (S, T) in ((R1, R2), (R2, R1)):
                    assert len(S[p][0]) == len(T[p][1])
                    for mvr, rcv in zip(S[p][0], T[p][1]): board.move(mvr, rcv); res[j].append(rcv)
                out.append(([], []))
            else:
                out.append((R1[p][0] + R2[p][0], R1[p][1] + R2[p][1]))
        return out
    final = up(root, top)
    assert all(not a and not b for a, b in final), "pairs left unplayed"
    for j, lst in res.items():
        for v in lst: assert board.C[v - board.lo] + board.height(v) == cert['h'] - 0 * j
    return res

def cmd_expandmix(files):
    _, states, src = load_all(verbose=False)
    for f in files:
        c = json.load(open(f)); key = None
        for k, s in src.items():
            if s[0] == 'mix' and s[1].get('_f') and os.path.samefile(s[1]['_f'], f): key = k
        h, top, n = key
        board = Big(top)
        realize(key, src, 1, board)
        cnt = [0] * 4
        for off, cups in enumerate(board.C):
            if cups:
                v = off + board.lo; j = board.height(v)
                assert cups + j == h, f"incomplete object at {v}: {cups} cups, height {j}"
                cnt[j] += 1
        assert tuple(cnt) == n, (cnt, n)
        assert sum(board.C) == 15 * 2 ** (top - 3)
        print(f"{os.path.basename(f)}: weight {h} on T_{top}: {board.n} moves replayed, population {tuple(cnt)} as claimed")

if __name__ == '__main__':
    a = sys.argv[1:]
    if a[0] == 'selftest': print("BFS == prefix distance on T_0..T_7:", selftest_dist())
    elif a[0] == 'direct': cmd_direct()
    elif a[0] == 'allv': cmd_allv()
    elif a[0] == 'brute': cmd_brute()
    elif a[0] == 'certs': cmd_certs()
    elif a[0] == 'asym': cmd_asym()
    elif a[0] == 'expandmix': cmd_expandmix(a[1:])

# ---------------------------------------------------------------- end-to-end root solutions (Thm 3.3 / Lemma 4.2 / Lemma 2.3)
class Full(Big):
    def __init__(self, h):
        import array
        self.top = h; self.lo = 1; self.hi = 2 ** (h + 1)
        self.C = array.array('i', [1]) * (self.hi - self.lo); self.n = 0

def solve_root(h, board, plan):
    """play a root solution of the copy of T_h formed by heap labels < 2^(h+1) (top part of board)."""
    kind, data = plan[h]
    if kind == 'trivial': return
    if kind == 'direct':
        for u, v in data['moves']: board.move(u, v)
        return
    if kind == 'shave':
        cert = data; K = cert['K']; Lmax = cert['Lmax']
        # heights inside the sub-copy T_h: board heights are relative to board.top, so build a shifted view
        objs = []
        for s in range(2 ** (h - Lmax), 2 ** (h - Lmax + 1)):
            got = realize_shave_rel(cert, s, board, h)
            for j, lst in got.items(): objs += lst
        for x in objs: board.move(x, 1)
        solve_root(h - K - 1, board, plan)
        return
    raise ValueError(kind)

def realize_shave_rel(cert, s, board, h):
    old = board.top; board.top = h          # heights relative to the current copy T_h
    try: return realize_shave(cert, s, board)
    finally: board.top = old

def cmd_root(hmax):
    plan = {0: ('trivial', None)}
    for f in glob.glob(os.path.join(ROOT, 'certs/direct_h*.json')):
        c = json.load(open(f)); plan[c['h']] = ('direct', c)
    shv = defaultdict(list)
    for f in glob.glob(os.path.join(ROOT, 'certs/shave_h*_K*.json')):
        c = json.load(open(f)); verify_shave(c); shv[c['h']].append(c)
    for h in range(1, hmax + 1):
        if h in plan: continue
        for c in sorted(shv[h], key=lambda c: c['K']):
            if h - c['K'] - 1 in plan: plan[h] = ('shave', c); break
    for h in range(3, hmax + 1):
        if h not in plan: print(f"T_{h}: no shave/direct route (state-based) - skipped"); continue
        B = Full(h)
        solve_root(h, B, plan)
        n = 2 ** (h + 1) - 1
        ok = B.C[0] == n and sum(B.C) == n
        route = []; x = h
        while plan[x][0] == 'shave': route.append(f"{x}-K{plan[x][1]['K']}"); x = x - plan[x][1]['K'] - 1
        route.append(f"{x}:{plan[x][0]}")
        print(f"T_{h}: full root solution {B.n} moves replayed from one cup per vertex; all cups on root: {ok}; route {' -> '.join(route)}", flush=True)
        assert ok

if __name__ == '__main__' and sys.argv[1] == 'root':
    cmd_root(int(sys.argv[2]))
