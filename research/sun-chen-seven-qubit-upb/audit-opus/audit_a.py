"""Independent referee checks for upb-seven-qubit. Run from audit-opus/: ../../upb-local-readable/audit-opus/venv/bin/python audit_a.py
Uses only the transcription in proof.md (retyped here) and the axes in ../certificate.json, ../obstruction.json.
Exact integer / Fraction arithmetic for all pass/fail claims; numpy only for an explicit POVM simulation."""
import json, itertools
from fractions import Fraction
import numpy as np

TABLE = """1 1 1 1 1 1 1
1 2 2 2 -1 2 2
-1 2 1 3 3 3 3
-1 1 2 4 4 4 -3
4 -1 5 -2 5 -3 5
4 -1 1 -3 6 -2 -5
-4 7 -2 7 -3 -1 7
-4 -7 -2 -3 6 8 -1
9 -7 -1 -4 -5 -8 -2
9 7 -1 -7 -4 -2 -5
-9 -2 -5 -1 -6 -4 -7"""
T = [list(map(int, l.split())) for l in TABLE.splitlines()]
N, S = 11, 7
SITES = range(S)

def load(fn):
    ax = json.load(open(fn))["axes"]
    return [{int(k): tuple(v) for k, v in a.items()} for a in ax]

def vec(ax, i, c):
    s = T[i][c]; x, y = ax[c][abs(s)]
    return (x, y) if s > 0 else (-y, x)   # real perp

def ip(u, v): return u[0]*v[0] + u[1]*v[1]

def rowdot(ax, i, j, sites):
    p = 1
    for c in sites: p *= ip(vec(ax, i, c), vec(ax, j, c))
    return p

def kron_rows(ax, sites):
    out = []
    for i in range(N):
        v = np.array([1.0])
        for c in sites: v = np.kron(v, np.array(vec(ax, i, c), float))
        out.append(v)
    return np.array(out)

def int_kron(ax, i, sites):
    v = [1]
    for c in sites:
        a, b = vec(ax, i, c); v = [x*a for x in v] + [x*b for x in v]  # order irrelevant if consistent
    return v

def rank_frac(rows):
    M = [[Fraction(x) for x in r] for r in rows]; rk = 0
    if not M: return 0
    cols = len(M[0])
    for c in range(cols):
        p = next((r for r in range(rk, len(M)) if M[r][c] != 0), None)
        if p is None: continue
        M[rk], M[p] = M[p], M[rk]
        for r in range(len(M)):
            if r != rk and M[r][c] != 0:
                f = M[r][c] / M[rk][c]; M[r] = [a - f*b for a, b in zip(M[r], M[rk])]
        rk += 1
    return rk

def nullspace_T(rows, dim):
    """basis of {x : <r,x>=0 for all r in rows} (real)."""
    M = [[Fraction(x) for x in r] for r in rows]; piv = []; rk = 0
    for c in range(dim):
        p = next((r for r in range(rk, len(M)) if M[r][c] != 0), None)
        if p is None: continue
        M[rk], M[p] = M[p], M[rk]
        M[rk] = [a / M[rk][c] for a in M[rk]]
        for r in range(len(M)):
            if r != rk and M[r][c] != 0:
                f = M[r][c]; M[r] = [a - f*b for a, b in zip(M[r], M[rk])]
        piv.append(c); rk += 1
    free = [c for c in range(dim) if c not in piv]; basis = []
    for f in free:
        x = [Fraction(0)]*dim; x[f] = Fraction(1)
        for k, c in enumerate(piv): x[c] = -M[k][f]
        basis.append(x)
    return basis

def report(name, ok):
    print(("PASS " if ok else "FAIL ") + name); return ok

def checks(fn, positive=True):
    ax = load(fn); allok = True
    # --- structure: every pair of rows has exactly one opposite column
    for i, j in itertools.combinations(range(N), 2):
        opp = [c for c in SITES if T[i][c] == -T[j][c]]
        assert len(opp) == 1, (i, j, opp)
    # --- faithfulness: within column, distinct symbols give non-parallel non-perp rays
    faithful = True
    for c in SITES:
        ks = list(ax[c])
        for k in ks: faithful &= (ax[c][k] != (0, 0))
        for k, l in itertools.combinations(ks, 2):
            u, v = ax[c][k], ax[c][l]
            if u[0]*v[1]-u[1]*v[0] == 0 or ip(u, v) == 0: faithful = False
        # all symbols used are defined
        assert {abs(T[i][c]) for i in range(N)} == set(ks)
    allok &= report(f"{fn}: faithful (distinct unordered bases per column)", faithful)
    # --- orthogonality on full 128-dim space, exact
    orth = all(rowdot(ax, i, j, SITES) == 0 for i, j in itertools.combinations(range(N), 2))
    allok &= report(f"{fn}: 11 rows pairwise orthogonal", orth)
    # cross-check with explicit tensors
    R = [int_kron(ax, i, SITES) for i in range(N)]
    orth2 = all(sum(a*b for a, b in zip(R[i], R[j])) == 0 for i, j in itertools.combinations(range(N), 2))
    allok &= report(f"{fn}: explicit 128-dim integer tensors orthogonal", orth2)
    # --- unextendibility (Bennett): a product orthogonal to all rows <=> choose per site a ray class
    # (rows whose factor equals v_c^perp) covering all rows. Enumerate all choices exactly.
    opts = []
    for c in SITES:
        classes = {}
        for i in range(N):
            s = T[i][c]; classes.setdefault(s, set()).add(i)
        # check classes are true ray classes: rows with same signed symbol identical rays; different -> nonparallel
        opts.append([frozenset()] + [frozenset(v) for v in classes.values()])
    best = 0
    for choice in itertools.product(*opts):
        best = max(best, len(frozenset().union(*choice)))
    allok &= report(f"{fn}: unextendible, max rows killable by a product = {best} < 11", best < N)
    # Bennett partition form: no partition into 7 groups with group c not spanning C^2 at site c.
    # equivalent to above (a group fails to span iff all its rays at c coincide). Also count how many
    # partitions of rows to sites exist where every group is a single ray-class: same enumeration.
    # --- bipartite cuts: UPB is extendible across every 3|4 cut (sanity, not claimed)
    return ax, allok

def gram(ax, sites):
    return [[rowdot(ax, i, j, sites) for j in range(N)] for i in range(N)]

def comp(s): return tuple(c for c in SITES if c not in s)

def protocol_check(ax, weights):
    ok = True
    for S4 in itertools.combinations(SITES, 4):
        key = "".join(str(c+1) for c in S4); w = weights[key]
        A = gram(ax, S4); B = gram(ax, comp(S4))
        G = [[w[i]*w[j]*A[i][j] for j in range(N)] for i in range(N)]
        d = [G[i][i] - sum(abs(G[i][j]) for j in range(N) if j != i) for i in range(N)]
        compat = all(G[i][j]*B[i][j] == 0 for i in range(N) for j in range(N) if i != j)
        ok &= d and min(d) > 0 and compat
        # explicit POVM simulation (float): build Y with Y^T Y = G, isometry, effects
        Y = []
        for i in range(N):
            r = np.zeros(N); r[i] = np.sqrt(d[i]); Y.append(r)
        for i, j in itertools.combinations(range(N), 2):
            if G[i][j] != 0:
                r = np.zeros(N); g = G[i][j]; r[i] = np.sqrt(abs(g)); r[j] = np.sign(g)*np.sqrt(abs(g)); Y.append(r)
        Y = np.array(Y)
        assert np.allclose(Y.T @ Y, np.array(G, float))
        a = kron_rows(ax, S4)                       # 11 x 16 sender vectors
        Wa = (np.array(w, float)[:, None]*a)       # rows w_i a_i
        # V maps Wa_i -> Y[:,i]; V = Y @ pinv(Wa^T)
        V = Y @ np.linalg.pinv(Wa.T)
        P = np.linalg.pinv(Wa.T) @ Wa.T if False else Wa.T @ np.linalg.pinv(Wa.T)  # projector onto span (16x16)
        assert np.allclose(V.T @ V, P, atol=1e-6), key
        effects = [np.outer(V[k], V[k]) for k in range(V.shape[0])] + [np.eye(16) - P]
        assert np.allclose(sum(effects), np.eye(16), atol=1e-6)
        assert all(np.linalg.eigvalsh(E).min() > -1e-7 for E in effects)
        an = a/np.linalg.norm(a, axis=1)[:, None]
        b = kron_rows(ax, comp(S4)); bn = b/np.linalg.norm(b, axis=1)[:, None]
        for E in effects:
            pr = np.einsum('ij,jk,ik->i', an, E, an)
            act = [i for i in range(N) if pr[i] > 1e-9]
            for i, j in itertools.combinations(act, 2):
                assert abs(bn[i] @ bn[j]) < 1e-9, (key, act)
            assert len(act) <= 2 or E is effects[-1] and len(act) == 0
    return ok

def direction_check(ax):
    """For every cut with smaller sender, decide exactly whether necessary condition (1) holds for SOME anchor r.
    If for some r it fails, one-way from the smaller side is impossible."""
    res = {}
    for k in (1, 2, 3):
        for Ssm in itertools.combinations(SITES, k):
            Rc = comp(Ssm)
            a = [int_kron(ax, i, Ssm) for i in range(N)]; D = 2**k
            B = gram(ax, Rc)
            refuted = []
            for r in range(N):
                others = [j for j in range(N) if j != r and B[r][j] == 0]
                allowed = []
                for m in range(len(others)+1):
                    for sub in itertools.combinations(others, m):
                        if all(B[x][y] == 0 for x, y in itertools.combinations(sub, 2)):
                            allowed.append((r,)+sub)
                maxi = [Tt for Tt in allowed if not any(set(Tt) < set(U) for U in allowed)]
                gens = []
                for Tt in maxi:
                    gens += nullspace_T([a[j] for j in range(N) if j not in Tt], D)
                rk = rank_frac(gens) if gens else 0
                rk2 = rank_frac(gens + [a[r]])
                if rk2 > rk: refuted.append(r)
            res["".join(str(c+1) for c in Ssm)] = refuted
    return res

def larger_sender_direct(ax):
    """Sanity: for a larger sender, condition (1) must hold for every r (since a protocol exists)."""
    bad = []
    for Sbig in itertools.combinations(SITES, 4):
        pass
    return bad

if __name__ == "__main__":
    ax1, ok1 = checks("../certificate.json")
    ax2, ok2 = checks("../obstruction.json")
    w = json.load(open("../certificate.json"))["weights"]
    report("assignment 1: weighted diagonal dominance + POVM simulation on all 35 four-site senders", protocol_check(ax1, w))
    # message count graph on 1234->567
    A = gram(ax1, (0, 1, 2, 3)); E = [(i, j) for i, j in itertools.combinations(range(N), 2) if A[i][j] != 0]
    tri = any(A[i][j] and A[j][k] and A[i][k] for i, j, k in itertools.combinations(range(N), 3))
    report(f"1234 nonorth graph: {len(E)} edges, triangle-free={not tri}", len(E) == 18 and not tri)
    res = direction_check(ax1)
    nref = sum(1 for v in res.values() if v)
    report(f"assignment 1: smaller-sender one-way refuted (exact, all anchors tried) on {nref}/63 cuts", nref == 63)
    print("  anchors that refute, per cut (first few):", list(res.items())[:6])
    # compare with direction.json anchors
    dj = json.load(open("../direction.json"))
    agree = all((dj[k][0]-1) in res[k] for k in dj)
    report("direction.json anchors are among exactly-refuting anchors", agree and len(dj) == 63)
    # obstruction second assignment
    for key, cyc in json.load(open("../obstruction.json"))["cycles"].items():
        Sd = tuple(int(c)-1 for c in key); Rc = comp(Sd)
        A = gram(ax2, Sd); B = gram(ax2, Rc)
        a_, b_, c_, d_ = [x-1 for x in cyc]
        lhs = 2*(abs(A[a_][b_])+abs(A[a_][c_])+abs(A[b_][d_])+abs(A[c_][d_]))
        rhs = A[a_][a_]+A[b_][b_]+A[c_][c_]+A[d_][d_]
        cond = B[a_][d_] != 0 and B[b_][c_] != 0
        norm_ok = all(4*A[x][y]**2 > A[x][x]*A[y][y] for x, y in [(a_, b_), (a_, c_), (b_, d_), (c_, d_)])
        report(f"assignment 2 sender {key}: B_ad,B_bc!=0 {cond}; violation {lhs}>{rhs}; normalized too {norm_ok}", cond and lhs > rhs and norm_ok)
    # assignment 2: is any smaller->larger also impossible etc. (info) ; also check direction for assignment 2 4-sender
    # Section 6: for random faithful real AND complex realizations, rank of rows {1,4,9,10,6,8,2,3} on 2346 is 8
    rng = np.random.default_rng(1)
    sites6 = (1, 2, 3, 5); bad = 0
    for trial in range(3000):
        axr = []
        for c in SITES:
            axr.append({k: rng.normal(size=2) + 1j*rng.normal(size=2) for k in ax1[c]})
        def cv(i, c):
            s = T[i][c]; x, y = axr[c][abs(s)]
            return np.array([x, y]) if s > 0 else np.array([-np.conj(y), np.conj(x)])
        rows = []
        for i in range(N):
            v = np.array([1.0+0j])
            for c in sites6: v = np.kron(v, cv(i, c))
            rows.append(v)
        rows = np.array(rows)
        sel = rows[[0, 3, 8, 9, 5, 7, 1, 2]]
        if np.linalg.matrix_rank(sel, tol=1e-8) < 8: bad += 1
        # projection onto complement of span rows 5..11 leaves some of rows 1..4 nonzero
    report(f"sec6: random complex faithful realizations with rank<8 on the 8 rows: {bad}/3000", bad == 0)
    # receiver orthogonality of labels 1-4 on 157 (pattern only)
    rec = (0, 4, 6)
    pat = all(any(T[i][c] == -T[j][c] for c in rec) for i, j in itertools.combinations(range(4), 2))
    report("sec6: labels 1-4 pairwise opposite somewhere on 157", pat)
    # strong-nonlocality sanity: on every 3|4 cut, is some sender row (4-qubit side) outside span of others?
    # (trivial orthogonality-preserving elimination: project onto that row's component orthogonal to the others)
    triv = 0
    for S4 in itertools.combinations(SITES, 4):
        a = [int_kron(ax1, i, S4) for i in range(N)]
        full = rank_frac(a)
        if any(rank_frac([a[j] for j in range(N) if j != r]) < full for r in range(N)): triv += 1
    print(f"INFO assignment 1: 3|4 cuts where a 4-qubit-side row lies outside the span of the others: {triv}/35")

def direction_sanity(ax, sizes=(4, 5, 6)):
    """Control: the same exact test must find NO refuting anchor when the larger block sends (protocol exists)."""
    hits = 0; tested = 0
    for k in sizes:
        for Sb in itertools.combinations(SITES, k):
            a = [int_kron(ax, i, Sb) for i in range(N)]; D = 2**k; B = gram(ax, comp(Sb)); tested += 1
            for r in range(N):
                others = [j for j in range(N) if j != r and B[r][j] == 0]
                allowed = [(r,)+sub for m in range(len(others)+1) for sub in itertools.combinations(others, m)
                           if all(B[x][y] == 0 for x, y in itertools.combinations(sub, 2))]
                maxi = [Tt for Tt in allowed if not any(set(Tt) < set(U) for U in allowed)]
                gens = []
                for Tt in maxi: gens += nullspace_T([a[j] for j in range(N) if j not in Tt], D)
                if rank_frac(gens + [a[r]]) > rank_frac(gens): hits += 1
    return hits, tested

if __name__ == "__main__":
    h, t = direction_sanity(ax1, (4,))
    report(f"control: necessary-condition test refutes nothing on the {t} four-site senders (hits={h})", h == 0)
