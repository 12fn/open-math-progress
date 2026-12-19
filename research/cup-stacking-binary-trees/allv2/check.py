#!/usr/bin/env python3
"""check.py -- independent exact checker for allv2/proof.md (plain Python 3, standard library only).

It shares no code with the search programs (xs.py, gen.py, build.py) and none with ../checker.py.
Vertices are heap indices in the infinite binary tree: root 1, children of v are 2v and 2v+1.
Game rule (R1, R2): the whole stack of u (k >= 1 cups) may move onto v iff v is non-empty and dist(u, v) = k.

  python3 check.py            verify every certificate and the reduction chains; print the theorem ranges
  python3 check.py explicit   additionally expand the chains into explicit move lists for T_h, h <= HEXP, and replay them
"""
import sys, os, json, glob


def _reject_number(tok):
    raise ValueError(f"non-integer number token in certificate: {tok!r}")


def _strict_load(path):
    """Load certificate JSON, rejecting floats, NaN and Infinity (all certificate data is integral)."""
    with open(path) as fh:
        return json.load(fh, parse_float=_reject_number, parse_constant=_reject_number)
HERE = os.path.dirname(os.path.abspath(__file__))
UP = os.path.dirname(HERE)

def depth(v):
    return v.bit_length() - 1

def dist(a, b):
    d = 0
    while a != b:
        if a > b: a >>= 1
        else: b >>= 1
        d += 1
    return d

def play(pos, moves, allowed=None, frozen=()):
    """Replay moves on the position pos (dict vertex -> cups), checking (R1), (R2) for each.
    allowed: if given, every source and target must lie in it. frozen: vertices that may never be a source."""
    for u, v in moves:
        if allowed is not None and (u not in allowed or v not in allowed):
            raise AssertionError("move %d->%d leaves the allowed vertex set" % (u, v))
        k = pos.get(u, 0)
        if k < 1: raise AssertionError("move %d->%d: empty source" % (u, v))
        if u in frozen: raise AssertionError("move %d->%d: frozen source" % (u, v))
        if pos.get(v, 0) < 1: raise AssertionError("move %d->%d: empty target (R1)" % (u, v))
        if u == v or dist(u, v) != k: raise AssertionError("move %d->%d: size %d, distance %d (R2)" % (u, v, k, dist(u, v)))
        pos[v] += k
        pos[u] = 0
    return pos

def tree(root, height):
    """vertex list of the complete subtree with the given root and height"""
    out = []
    for d in range(height + 1):
        out.extend(range(root << d, (root + 1) << d))
    return out

def shift(x, v):
    """image of vertex x (tree rooted at 1) in the copy rooted at v"""
    d = depth(x)
    return (v << d) + (x - (1 << d))

# ---------------------------------------------------------------- targets: explicit solutions
def check_target_moves(h, t, moves):
    """all cups of T_h end on the vertex 2^t (depth t)"""
    V = tree(1, h)
    pos = play({v: 1 for v in V}, moves, allowed=set(V))
    r = 1 << t
    assert pos[r] == len(V) and all(pos[v] == 0 for v in V if v != r), "not all cups on the target"

# ---------------------------------------------------------------- export certificates Z(m, l, c)
def zset(m, l, c):
    """vertices of the export problem Z(m, l, c): g = 2^c, T_m = subtree of height m below g,
    tail = the l vertices 2^(c-1), ..., 2^(c-l) directly above g; the sink is the vertex 1.   X(m, c) = Z(m, 1, c)."""
    assert m >= 0 and l >= 0 and c >= l + 1
    return [1 << (c - i) for i in range(1, l + 1)] + tree(1 << c, m)

def check_z_moves(m, l, c, moves):
    V = zset(m, l, c)
    pos = {v: 1 for v in V}
    pos[1] = 1                       # the sink carries a cup of its own (any positive number would do: it never moves)
    play(pos, moves, allowed=set(V) | {1}, frozen={1})
    assert pos[1] == 1 + len(V) and all(pos[v] == 0 for v in V), "not all cups on the sink"

# ---------------------------------------------------------------- shave certificates (Definition 3.1)
def check_shave(cert):
    """returns (w, K, Leff, pop): the certificate is valid and gives B(w, K, Leff), Leff = the last level with a step;
    pop = dict height j -> number of objects (w - j, j) in D(s), s of height Leff"""
    w, K, L0, L1, Lmax = cert['h'], cert['K'], cert['L0'], cert['L1'], cert['Lmax']
    assert isinstance(w, int) and isinstance(K, int) and 0 <= K <= L0 <= Lmax
    X = {}
    nblocks = 0
    for pop, cnt, moves in cert['base']:
        assert isinstance(cnt, int) and cnt >= 1
        V = tree(1, K)
        pos = play({v: 1 for v in V}, [tuple(mv) for mv in moves], allowed=set(V))
        got = sorted((pos[v], K - depth(v)) for v in V if pos[v])
        assert got == sorted((a, j) for a, j in pop), "block moves do not give the stated population"
        for ty in got: X[ty] = X.get(ty, 0) + cnt
        nblocks += cnt
    assert nblocks == 2 ** (L0 - K), "wrong number of blocks"
    by_level = {}
    for L, (b, j), i, k, u in cert['steps']:
        assert L0 < L <= Lmax and 0 <= i <= K and 0 <= j <= K and k >= 1 and u >= 1 and b >= 1
        by_level.setdefault(L, []).append((b, j, i, k, u))
    for L in range(L0 + 1, Lmax + 1):
        unit = 2 ** max(0, L - 1 - L1)
        used = {}
        made = {}
        for b, j, i, k, u in by_level.get(L, []):
            a = 2 * L - i - j
            assert a >= 1
            n = u * unit
            used[(b, j)] = used.get((b, j), 0) + n
            used[(a, i)] = used.get((a, i), 0) + k * n
            made[(b + k * a, j)] = made.get((b + k * a, j), 0) + n
        Y = {}
        for ty in set(X) | set(made) | set(used):
            rest = X.get(ty, 0) - used.get(ty, 0)
            assert rest >= 0, "type over-used at level %d" % L
            rest += made.get(ty, 0)
            if rest: Y[ty] = 2 * rest
        X = Y
    assert sum(a * n for (a, j), n in X.items()) == 2 ** (Lmax - K) * (2 ** (K + 1) - 1)   # cup count (sanity)
    # After the last level that has steps the population only doubles, so it already has uniform weight there:
    # the certificate, truncated at Leff, is a valid certificate at level Leff (Leff <= Lmax).
    Leff = max([L0] + list(by_level))
    out = {}
    for (a, j), n in X.items():
        assert a + j == w and 0 <= j <= K, "object of wrong weight"
        assert n % 2 ** (Lmax - Leff) == 0
        out[j] = n // 2 ** (Lmax - Leff)
    return w, K, Leff, out

# ---------------------------------------------------------------- mix certificates (Definition 4.3), K = 3
def check_mix(cert, states):
    """states: set of verified K=3 states (v, level, (n0,n1,n2,n3)). Returns the state given by Lemma M."""
    h, v0, d, l, N, top = (int(cert[k]) for k in ('h', 'v0', 'd', 'lev', 'N', 'top'))
    assert h == 2 * v0 + d and v0 >= 4 and l >= 3 and N >= 0 and top <= h
    L0 = l + N
    comp = []
    for s, lc, vec, t in cert['classes']:
        s, lc, t = int(s), int(lc), int(t)
        vec = tuple(int(z) for z in vec)
        assert s >= 0 and t >= 1 and lc <= l and len(vec) == 4
        assert v0 + s < h and (v0 + s, lc, vec) in states, "component is not a verified state"
        comp.append((s, [t * 2 ** (l - lc) * z for z in vec]))
    assert sum(int(q[3]) for q in cert['classes']) == 2 ** N
    use = [[0] * 4 for _ in comp]
    F = [0] * 4
    for c, i, c2, j, x in cert['pairs']:
        x = int(x)
        assert x >= 1 and 0 <= c < len(comp) and 0 <= c2 < len(comp) and 0 <= i <= 3 and 0 <= j <= 3
        s, s2 = comp[c][0], comp[c2][0]
        assert i == s + s2 - d and (v0 + s + j) % 2 == 0 and v0 + s - i >= 1
        lam = (v0 + s + j) // 2
        assert L0 + 1 <= lam <= top
        use[c][i] += x
        use[c2][j] += x
        F[j] += x
    assert use == [y for _, y in comp], "objects not used exactly once"
    vec = tuple(f * 2 ** (top - L0) for f in F)
    assert sum(vec[j] * (h - j) for j in range(4)) == 15 * 2 ** (top - 3)        # cup count (sanity)
    return (h, top, vec)

# ---------------------------------------------------------------- explicit expansion of a shave certificate
def expand_shave(cert, root, out):
    """Append to `out` explicit moves realising the certificate in S(root), root of height Lmax (proof of Lemma 3.2(a)).
    Returns the list of (vertex, size, height) of the resulting objects. Used only for the cross-check `explicit`."""
    K, L0, L1 = cert['K'], cert['L0'], cert['L1']
    Lmax = max([L0] + [st[0] for st in cert['steps']])          # effective level, as returned by check_shave
    options = []
    for pop, cnt, moves in cert['base']:
        options += [[tuple(mv) for mv in moves]] * cnt
    by_level = {}
    for L, (b, j), i, k, u in cert['steps']:
        by_level.setdefault(L, []).append((b, j, i, k, u))
    counter = [0]
    def build(v, L):
        if L == K:
            mv = options[counter[0] % len(options)]
            counter[0] += 1
            pos = {x: 1 for x in tree(1, K)}
            play(pos, mv)
            out.extend((shift(a, v), shift(b, v)) for a, b in mv)
            res = {}
            for x, n in pos.items():
                if n: res.setdefault((n, K - depth(x)), []).append(shift(x, v))
            return res
        A = build(2 * v, L - 1)
        B = build(2 * v + 1, L - 1)
        if L > L0:
            unit = 2 ** max(0, L - 1 - L1)
            done = []
            for b, j, i, k, u in by_level.get(L, []):
                a = 2 * L - i - j
                for S, R in ((A, B), (B, A)):
                    for _ in range(u * unit):
                        r = R[(b, j)].pop()
                        for _ in range(k):
                            out.append((S[(a, i)].pop(), r))
                        done.append((R, (b + k * a, j), r))
            for R, ty, r in done:
                R.setdefault(ty, []).append(r)
        for ty, lst in B.items():
            A.setdefault(ty, []).extend(lst)
        return {ty: lst for ty, lst in A.items() if lst}
    res = build(root, Lmax)
    return [(x, a, j) for (a, j), lst in res.items() for x in lst]

# ---------------------------------------------------------------- loading and verifying all data
def load_all(verbose=True):
    D = {}
    # (a) explicit target solutions: Theorem B data of the parent directory (h <= 6), and ours (tt/)
    D['target'] = {}
    for f in sorted(glob.glob(os.path.join(UP, 'certs_allv', 'h*_t*.json'))) + sorted(glob.glob(os.path.join(HERE, 'tt', 'h*_t*.json'))):
        c = _strict_load(f)
        h, t = int(c['h']), int(c['t'])
        mv = [tuple(x) for x in c['moves']]
        check_target_moves(h, t, mv)
        D['target'][(h, t)] = mv
    # (b) explicit export certificates
    D['zdirect'] = {}
    for f in sorted(glob.glob(os.path.join(HERE, 'xc', 'x_m*_c*.json'))) + sorted(glob.glob(os.path.join(HERE, 'zc', 'z_m*_l*_c*.json'))):
        c = _strict_load(f)
        m, l, cc = int(c['m']), int(c.get('l', 1)), int(c['c'])
        mv = [tuple(x) for x in c['moves']]
        check_z_moves(m, l, cc, mv)
        D['zdirect'][(m, l, cc)] = mv
    # (c) shave certificates: ours (sc/) and those of the parent directory (certs/, certs_state/), all re-verified here
    D['shave'] = {}            # (w, K) -> (Lmax, cert) with the smallest Lmax
    states = set()
    nsh = 0
    for f in sorted(glob.glob(os.path.join(HERE, 'sc', '*.json'))) + sorted(glob.glob(os.path.join(UP, 'certs', 'shave_*.json'))) \
            + sorted(glob.glob(os.path.join(UP, 'certs_state', '*.json'))):
        c = _strict_load(f)
        w, K, Lmax, pop = check_shave(c)
        nsh += 1
        if (w, K) not in D['shave'] or D['shave'][(w, K)][0] > Lmax:
            D['shave'][(w, K)] = (Lmax, c)
        if K == 3:
            for up in range(0, int(c['Lmax']) - Lmax + 1):       # Fact (iii) of ../proof.md: the state doubled `up` times
                states.add((w, Lmax + up, tuple(pop.get(j, 0) * 2 ** up for j in range(4))))
    # (d) mix certificates of the parent directory, re-verified in increasing order of weight
    mix = [_strict_load(f) for f in glob.glob(os.path.join(UP, 'mixc', 'mix_h*.json'))]
    mix.sort(key=lambda c: int(c['h']))
    for c in mix:
        states.add(check_mix(c, states))
    D['lev'] = {}              # (w, K) -> smallest level of a verified certificate turning the bottom K+1 layers into weight w
    for (w, K), (Lmax, c) in D['shave'].items():
        D['lev'][(w, K)] = Lmax
    for (w, l, vec) in states:
        if D['lev'].get((w, 3), 10 ** 9) > l: D['lev'][(w, 3)] = l
    if verbose:
        print("verified: %d explicit target solutions, %d explicit export certificates, %d shave certificates, %d mix certificates"
              % (len(D['target']), len(D['zdirect']), nsh, len(mix)))
    return D

WMAX = 2020      # weights up to WMAX are covered by verified certificates; beyond that by Corollary 7.3 of ../proof.md
LMAXT = 6        # longest tail considered
KS = (3, 2, 1)

def z_table(D, cmax, mmax=None):
    """Z[(m, l, c)] = how Z(m, l, c) is established, for 0 <= l <= LMAXT, l + 1 <= c <= cmax, m + c <= WMAX:
       ('direct',)   explicit moves, replayed;
       ('shave', K)  Lemma 2: Z(m-K-1, l, c) and a certificate of weight m + c for K at a level <= m;
       ('split',)    Lemma 3: Z(m-1, l+1, c+1) and Z(m-1, 0, c+1)."""
    Z = {}
    lev = D['lev']
    top = WMAX if mmax is None else mmax
    for m in range(0, top + 1):
        for c in range(1, cmax + 1):
            if m + c > WMAX: break
            for l in range(0, min(LMAXT, c - 1) + 1):
                if (m, l, c) in D['zdirect']:
                    Z[(m, l, c)] = ('direct',)
                    continue
                for K in KS:
                    if m - K - 1 >= 0 and (m - K - 1, l, c) in Z and lev.get((m + c, K), 10 ** 9) <= m:
                        Z[(m, l, c)] = ('shave', K)
                        break
                else:
                    if m >= 1 and (m - 1, l + 1, c + 1) in Z and (m - 1, 0, c + 1) in Z:
                        Z[(m, l, c)] = ('split',)
    return Z

def root_table(D, hmax):
    """R[h] = how root-solvability of T_h is established for h <= hmax <= WMAX (re-derivation of [C5] of ../proof.md):
    explicit moves (h = 0, 1, 3..7), or Lemma 3.2(b) + Theorem 3.3 there: a certificate of weight h for K at a level <= h
    and the root of T_(h-K-1)."""
    R = {0: ('trivial',)}
    for h in range(1, hmax + 1):
        f = os.path.join(UP, 'certs', 'direct_h%d.json' % h)
        if os.path.exists(f):
            c = _strict_load(f)
            assert int(c['h']) == h
            check_target_moves(h, 0, [tuple(x) for x in c['moves']])
            R[h] = ('direct',)
            continue
        for K in KS:
            if h - K - 1 >= 0 and (h - K - 1) in R and D['lev'].get((h, K), 10 ** 9) <= h:
                R[h] = ('shave', K)
                break
    return R

def export_run(Z, m, c):
    """G(m, c): the least l >= 1 such that Z(m, l, c) and Z(m-d, 0, c-d), d = 1..l-1, are all in the table (None if none).
    This is the export hypothesis of Lemma 1 for the pair (h, t) = (m + 1, c - 1) with a run of length l."""
    for l in range(1, min(LMAXT, c - 1) + 1):
        if (m, l, c) in Z and all((m - d, 0, c - d) in Z for d in range(1, l)):
            return l
    return None

def a_table(D, Z, hmax):
    """A[(h, t)] = how solvability of a depth-t vertex of T_h is established, for h <= hmax.
    t = 0: root table.  Else explicit moves, or Lemma 1 with a run of length l:
    A(h-l, t-l), Z(h-1, l, t+1) and Z(h-1-d, 0, t+1-d) for d = 1..l-1."""
    A = {}
    R = root_table(D, hmax)
    for h in range(0, hmax + 1):
        if h in R: A[(h, 0)] = ('root',)
        for t in range(1, h + 1):
            if (h, t) in D['target']:
                A[(h, t)] = ('direct',)
                continue
            for l in range(1, min(LMAXT, t) + 1):
                if (h - l, t - l) in A and (h - 1, l, t + 1) in Z and all((h - 1 - d, 0, t + 1 - d) in Z for d in range(1, l)):
                    A[(h, t)] = ('lemma1', l)
                    break
    return A

# ---------------------------------------------------------------- explicit expansion (cross-check only)
USED = {}

def z_moves(D, Z, m, l, c):
    """explicit moves for Z(m, l, c) in host coordinates, or None if a state coming from a mix certificate is involved"""
    how = Z.get((m, l, c))
    if how is None: return None
    USED['Z ' + ' '.join(str(x) for x in how)] = USED.get('Z ' + ' '.join(str(x) for x in how), 0) + 1
    if how[0] == 'shave' and D['shave'].get((m + c, how[1]), (0, {'L0': 1, 'K': 0}))[1]['L0'] == how[1]:
        USED['band certificate with L0 = K'] = USED.get('band certificate with L0 = K', 0) + 1
    if how[0] == 'direct': return list(D['zdirect'][(m, l, c)])
    if how[0] == 'split':
        left = z_moves(D, Z, m - 1, l + 1, c + 1)
        right = z_moves(D, Z, m - 1, 0, c + 1)
        if left is None or right is None: return None
        def sib(x):                   # subtree below 2^(c+1)  ->  subtree below 2^(c+1) + 1 ; sink fixed
            return x if x == 1 else x + (1 << (depth(x) - c - 1))
        return left + [(sib(a), sib(b)) for a, b in right]
    K = how[1]
    if (m + c, K) not in D['shave'] or D['shave'][(m + c, K)][0] > m: return None
    Lmax, cert = D['shave'][(m + c, K)]
    rest = z_moves(D, Z, m - K - 1, l, c)
    if rest is None: return None
    out = []
    g = 1 << c
    objs = []
    for s in range(g << (m - Lmax), (g + 1) << (m - Lmax)):
        objs += expand_shave(cert, s, out)
    out += [(x, 1) for x, a, j in objs]
    return out + rest

def root_moves(D, e):
    """explicit root solution of T_e (cross-check only): stored moves for e <= 7, else Lemma 3.2 / Theorem 3.3 of ../proof.md"""
    if e == 0: return []
    f = os.path.join(UP, 'certs', 'direct_h%d.json' % e)
    if os.path.exists(f):
        mv = [tuple(x) for x in _strict_load(f)['moves']]
        check_target_moves(e, 0, mv)
        return mv
    for K in KS:
        if (e, K) in D['shave'] and D['shave'][(e, K)][0] <= e and e - K - 1 >= 0 and e - K - 1 != 2:
            Lmax, cert = D['shave'][(e, K)]
            rest = root_moves(D, e - K - 1)
            if rest is None: continue
            out = []
            objs = []
            for s in range(1 << (e - Lmax), 2 << (e - Lmax)):
                objs += expand_shave(cert, s, out)
            return out + [(x, 1) for x, a, j in objs] + rest
    return None

def a_moves(D, Z, A, h, t):
    how = A.get((h, t))
    if how is None: return None
    USED['A ' + ' '.join(str(x) for x in how)] = USED.get('A ' + ' '.join(str(x) for x in how), 0) + 1
    if how[0] == 'direct': return list(D['target'][(h, t)])
    if how[0] == 'root': return root_moves(D, h)
    l = how[1]
    inner = a_moves(D, Z, A, h - l, t - l)
    if inner is None: return None
    r = 1 << t                          # the target; the path from the root is p_d = 2^d
    out = [(shift(a, 1 << l), shift(b, 1 << l)) for a, b in inner]
    for d in range(l - 1, -1, -1):      # subtree hanging off p_d: root g_d = 2^(d+1) + 1, height h-1-d, at distance t+1-d from r
        m, c = h - 1 - d, t + 1 - d
        zm = z_moves(D, Z, m, l if d == 0 else 0, c)
        if zm is None: return None
        gd = (1 << (d + 1)) + 1
        def host(x, c=c, gd=gd):        # sink -> r, a_i (i < c) -> path vertex at distance i from r, D(2^c) -> D(g_d)
            if x == 1: return r
            if depth(x) < c: return 1 << (t - depth(x))
            return shift(x - (1 << depth(x)) + (1 << (depth(x) - c)), gd)
        out += [(host(a), host(b)) for a, b in zm]
    return out

# ---------------------------------------------------------------- main
def summary(D, cmax=40, hmax=120):
    Z = z_table(D, cmax + LMAXT + 2)
    A = a_table(D, Z, hmax)
    # (1) all vertices for small h
    H = 3
    while H + 1 <= hmax and all((H + 1, t) in A for t in range(H + 2)): H += 1
    # (2) for each c: mG(c) = least m0 such that G(m, c) holds for every m0 <= m <= WMAX - c, provided also
    #     X(m, c) = Z(m, 1, c) is in the table for the last four values m = WMAX - c - 3, ..., WMAX - c
    mG = {}
    for c in range(2, cmax + 1):
        if not all((WMAX - c - i, 1, c) in Z for i in range(4)): continue
        m = WMAX - c
        while m - 1 >= 0 and export_run(Z, m - 1, c) is not None: m -= 1
        mG[c] = m
    # (3) largest Dd such that, with HB = max(7, mG(c) : 2 <= c <= Dd + 1):
    #     A(h, t) is in the table for all 4 <= h <= max(HB + 1, Dd + 3) and 0 <= t <= min(Dd, h).  (Theorem C of proof.md.)
    Dd = 0
    HB = 7
    while Dd + 2 in mG:
        hb = max(HB, mG[Dd + 2])
        if hb + 1 > hmax or WMAX - (Dd + 2) - 4 < hb: break
        if not all((h, t) in A for h in range(4, max(hb + 1, Dd + 4) + 1) for t in range(0, min(Dd + 1, h) + 1)): break
        Dd += 1
        HB = hb
    return Z, A, H, mG, Dd, HB

def main():
    explicit = len(sys.argv) > 1 and sys.argv[1] == 'explicit'
    hexp = int(sys.argv[2]) if len(sys.argv) > 2 else 10
    D = load_all()
    assert all((w, 3) in D['lev'] and 4 * D['lev'][(w, 3)] <= w + 16 for w in range(76, WMAX + 1)), "[K8] fails"
    print("[K8] for every 76 <= v <= %d there is a verified K=3 state of weight v at a level Lam with 4 Lam <= v + 16" % WMAX)
    hmax = 120
    Z, A, H, m0, Dd, HB = summary(D, hmax=hmax)
    print("ALL VERTICES: every vertex of T_h is a solvable target for every h with 4 <= h <= %d" % H)
    if H < hmax:
        print("   first height not completely covered: T_%d, missing depths %s" % (H + 1, [t for t in range(H + 2) if (H + 1, t) not in A]))
    print("EXPORT: the export hypothesis G(m, c) of Lemma 1 is established for all mG(c) <= m <= %d - c, where" % WMAX)
    print("   " + ", ".join("mG(%d)=%d" % (c, m0[c]) for c in sorted(m0)))
    print("BOUNDED DEPTH: finite hypotheses of Theorem C verified with D = %d (and HB = %d):" % (Dd, HB))
    print("   => every vertex of depth <= %d of T_h is a solvable target for every h >= 4" % Dd)
    if explicit:
        n = 0
        Hc = 3
        for h in range(4, hexp + 1):
            full = True
            for t in range(0, h + 1):
                mv = a_moves(D, Z, A, h, t)
                if mv is None:
                    full = False
                    print("   explicit: T_%d depth %d: no explicit expansion (%s)" % (h, t, A.get((h, t))))
                    continue
                assert len(mv) == 2 ** (h + 1) - 2
                check_target_moves(h, t, mv)
                n += 1
            if full and Hc == h - 1: Hc = h
            print("   explicit replay done for T_%d" % h, flush=True)
        print("EXPLICIT: complete (every depth 0..h replayed from an explicit move list) for every 4 <= h <= %d" % Hc)
        print("EXPLICIT: %d chains expanded into move lists on T_h (4 <= h <= %d) and replayed under the rules" % (n, hexp))
        print("   rules used in these expansions (with multiplicity): " + ", ".join("%s: %d" % kv for kv in sorted(USED.items())))
        ne = 0
        for f in sorted(glob.glob(os.path.join(HERE, 'explicit', 'h*_t*.json'))):
            c = _strict_load(f)
            check_target_moves(int(c['h']), int(c['t']), [tuple(x) for x in c['moves']])
            ne += 1
        print("   %d stored explicit solutions in explicit/ replayed" % ne)

if __name__ == "__main__":
    main()
