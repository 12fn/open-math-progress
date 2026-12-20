"""Independent exact adjudication of Sun & Chen arXiv:2102.11553v1 Theorem 3.
Pure Python, Fractions only. Run from this folder: python3 -B adjudicate.py [nrandom]
Array transcribed directly from (B1) of the paper (cross-checked against Eq. (3)).
Entry (k, p): symbol a_{k,col}, p=1 means primed a'_{k,col}.
"""
import sys, json, random, itertools
from fractions import Fraction as F

# (B1) of the paper, read row by row. 'k' = a_{k,c}, "k'" = a'_{k,c}
B1 = """
1 1 1 1 1 1 1
1 2 2 2 1' 2 2
1' 2 1 3 3 3 3
1' 1 2 4 4 4 3'
4 1' 5 2' 5 3' 5
4 1' 1 3' 6 2' 5'
4' 7 2' 7 3' 1' 7
4' 7' 2' 3' 6 8 1'
9 7' 1' 4' 5' 8' 2'
9 7 1' 7' 4' 2' 5'
9' 2' 5' 1' 6' 4' 7'
"""
ROWS = [[(int(t.rstrip("'")), t.endswith("'")) for t in line.split()] for line in B1.strip().splitlines()]
N, Q = len(ROWS), 7
assert N == 11 and all(len(r) == 7 for r in ROWS)

# --- combinatorics: each pair of rows has exactly one column with (same k, opposite prime)
def opp_cols(i, j):
    return [c for c in range(Q) if ROWS[i][c][0] == ROWS[j][c][0] and ROWS[i][c][1] != ROWS[j][c][1]]
for i, j in itertools.combinations(range(N), 2):
    assert len(opp_cols(i, j)) == 1, (i, j)
OPP = {(i, j): opp_cols(i, j)[0] for i, j in itertools.combinations(range(N), 2)}
pcount = [sum(1 for v in OPP.values() if v == c) for c in range(Q)]
assert pcount == [10, 10, 11, 6, 6, 6, 6], pcount   # matches (A31)

# compare with our sweep's transcription (proof.md table) -- independent check
OURS = [[1,1,1,1,1,1,1],[1,2,2,2,-1,2,2],[-1,2,1,3,3,3,3],[-1,1,2,4,4,4,-3],[4,-1,5,-2,5,-3,5],
        [4,-1,1,-3,6,-2,-5],[-4,7,-2,7,-3,-1,7],[-4,-7,-2,-3,6,8,-1],[9,-7,-1,-4,-5,-8,-2],
        [9,7,-1,-7,-4,-2,-5],[-9,-2,-5,-1,-6,-4,-7]]
SAME_AS_SWEEP = all((abs(OURS[i][c]), OURS[i][c] < 0) == ROWS[i][c] for i in range(N) for c in range(Q))

SYMS = [sorted({ROWS[i][c][0] for i in range(N)}) for c in range(Q)]

def vec(assign, c, k, primed):
    x, y = assign[c][k]
    return (F(-y), F(x)) if primed else (F(x), F(y))

def faithful(assign):
    for c in range(Q):
        ks = SYMS[c]
        for k in ks:
            x, y = assign[c][k]
            if x == 0 and y == 0: return False
        for k1, k2 in itertools.combinations(ks, 2):
            (a, b), (d, e) = assign[c][k1], assign[c][k2]
            if a*e - b*d == 0 or a*d + b*e == 0: return False   # parallel or perpendicular
    return True

def local_ip(assign, i, j, cols):
    p = F(1)
    for c in cols:
        u = vec(assign, c, *ROWS[i][c]); v = vec(assign, c, *ROWS[j][c])
        p *= u[0]*v[0] + u[1]*v[1]
    return p

def kron_state(assign, i, cols):
    s = [F(1)]
    for c in cols:
        u = vec(assign, c, *ROWS[i][c])
        s = [a*b for a in s for b in u]
    return s

def unextendible(assign):
    # site c can annihilate at most one ray class; classes = (k,primed) at that site
    fam = {frozenset()}
    for c in range(Q):
        classes = {}
        for i in range(N): classes.setdefault(ROWS[i][c], set()).add(i)
        new = set()
        for U in fam:
            new.add(U)
            for cl in classes.values(): new.add(U | frozenset(cl))
        fam = new
    return max(len(U) for U in fam) < N

# ---------- linear algebra helpers (floats only for *searching* certificates)
def matvec(M, v): return [sum(M[i][j]*v[j] for j in range(len(v))) for i in range(len(M))]
def perron(K, iters=4000):
    n = len(K); v = [1.0]*n; lam = 0.0
    for _ in range(iters):
        w = [sum(K[i][j]*v[j] for j in range(n)) + 1e-300 for i in range(n)]
        lam = max(w); v = [x/lam for x in w]
    return lam, v

def to_frac(x, den=10**6):
    return F(round(x*den), den)

# ---------- five -> two (sender = 5-qubit block, receiver = 2 qubits)
def five_to_two(assign, recv):
    send = [c for c in range(Q) if c not in recv]
    G = [[local_ip(assign, i, j, send) for j in range(N)] for i in range(N)]
    Bm = [[local_ip(assign, i, j, recv) for j in range(N)] for i in range(N)]
    # receiver-orthogonal graph R
    R = {(i, j) for i in range(N) for j in range(N) if i != j and Bm[i][j] == 0}
    # structural facts used by the criterion (checked, not assumed)
    for i in range(N):
        for j in range(N):
            if i != j and G[i][j] != 0: assert (i, j) in R   # sender overlap only where receiver orthogonal
    tri = any((a, b) in R and (b, c) in R and (a, c) in R for a, b, c in itertools.combinations(range(N), 3))
    # if R is triangle-free, factor-width-2 (SDD) is necessary AND sufficient; otherwise SDD is only sufficient
    # N&S: one-way 5->2 perfect  <=>  G has factor width <= 2 on R  <=>  comparison matrix M(G) PSD
    # positive certificate: weights w>0 with  w_i G_ii > sum_j w_j |G_ij|  (strict SDD), exact check.
    D = [float(G[i][i]) for i in range(N)]
    K = [[(abs(float(G[i][j]))/D[i] if i != j else 0.0) for j in range(N)] for i in range(N)]
    lam, v = perron(K)
    res = {"rho": lam, "R_has_triangle": tri}
    if lam < 1:
        # exact: solve (I - K) w = 1 over Q, K_ij = |G_ij|/G_ii. If rho(K)<1 then w > 0 and slack = G_ii.
        Kq = [[(abs(G[i][j])/G[i][i] if i != j else F(0)) for j in range(N)] for i in range(N)]
        Aug = [[(F(1) if i == j else F(0)) - Kq[i][j] for j in range(N)] + [F(1)] for i in range(N)]
        for c in range(N):
            p = next(i for i in range(c, N) if Aug[i][c] != 0); Aug[c], Aug[p] = Aug[p], Aug[c]
            Aug[c] = [a / Aug[c][c] for a in Aug[c]]
            for i in range(N):
                if i != c and Aug[i][c] != 0:
                    f = Aug[i][c]; Aug[i] = [a - f*b for a, b in zip(Aug[i], Aug[c])]
        w = [Aug[i][N] for i in range(N)]
        d = [w[i]*G[i][i] - sum(w[j]*abs(G[i][j]) for j in range(N) if j != i) for i in range(N)]
        if all(x > 0 for x in w) and all(x > 0 for x in d):
            Gw = [[w[i]*w[j]*G[i][j] for j in range(N)] for i in range(N)]
            dd = [Gw[i][i] - sum(abs(Gw[i][j]) for j in range(N) if j != i) for i in range(N)]
            assert all(x > 0 for x in dd)
            # reconstruct Y^T Y symbolically: diag = dd_i + sum_j |Gw_ij| = Gw_ii ; offdiag = |Gw_ij|*sgn = Gw_ij
            recon_ok = all((dd[i] + sum(abs(Gw[i][j]) for j in range(N) if j != i)) == Gw[i][i] for i in range(N))
            outcomes = [(i,) for i in range(N)] + [(i, j) for i in range(N) for j in range(i+1, N) if Gw[i][j] != 0]
            assert all(len(o) == 1 or Bm[o[0]][o[1]] == 0 for o in outcomes)
            res.update(ok=True, weights=[str(x) for x in w], n_outcomes=len(outcomes), recon=recon_ok,
                       min_slack=str(min(d)))
            return res
    # negative certificate: rational z with z^T M(G) z < 0
    s = [D[i]**0.5 for i in range(N)]
    Ks = [[(abs(float(G[i][j]))/(s[i]*s[j]) if i != j else 0.0) for j in range(N)] for i in range(N)]
    lam2, u = perron(Ks)
    z = [to_frac(u[i]/s[i], 10**9) for i in range(N)]
    q = sum(z[i]*z[i]*G[i][i] for i in range(N)) - sum(z[i]*z[j]*abs(G[i][j]) for i in range(N) for j in range(N) if i != j)
    res.update(ok=False, rho_sym=lam2, certified_infeasible=(q < 0 and not tri), zMz=float(q))
    return res

# ---------- two -> five (sender = 2 qubits): exact necessary span test
def rank(M):
    M = [row[:] for row in M]; r = 0
    if not M: return 0
    cols = len(M[0])
    for c in range(cols):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]/M[r][c]; M[i] = [a - f*b for a, b in zip(M[i], M[r])]
        r += 1
    return r

def nullspace(M, n):
    # basis of {x in Q^n : M x = 0}
    M = [row[:] for row in M]; piv = []; r = 0
    for c in range(n):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        M[r] = [a / M[r][c] for a in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]; M[i] = [a - f*b for a, b in zip(M[i], M[r])]
        piv.append(c); r += 1
    free = [c for c in range(n) if c not in piv]
    basis = []
    for fc in free:
        x = [F(0)]*n; x[fc] = F(1)
        for k, pc in enumerate(piv): x[pc] = -M[k][fc]
        basis.append(x)
    return basis

def two_to_five(assign, send):
    recv = [c for c in range(Q) if c not in send]
    A = [kron_state(assign, i, send) for i in range(N)]      # 11 x 4, real
    Bm = [[local_ip(assign, i, j, recv) for j in range(N)] for i in range(N)]
    W_rank = rank(A)
    # cliques of receiver-orthogonality = sets with all pairs B_ij = 0; enumerate maximal ones
    Rorth = lambda i, j: Bm[i][j] == 0
    cliques = []
    def ext(cur, cand):
        if not cand:
            cliques.append(cur); return
        maximal = True
        for k in list(cand):
            pass
        # Bron-Kerbosch-lite
    # simple Bron-Kerbosch
    def bk(Rs, P, X):
        if not P and not X: cliques.append(Rs); return
        for v in list(P):
            bk(Rs | {v}, {u for u in P if Rorth(u, v)}, {u for u in X if Rorth(u, v)})
            P = P - {v}; X = X | {v}
    bk(set(), set(range(N)), set())
    # achievable outcome amplitude vectors v(omega)_i = <omega|a_i>; v in col-space W of A (as A @ omega)
    # restricted to clique T: omega in null of rows a_i, i notin T. Collect v's, check span == W.
    span = []
    for T in cliques:
        rows_out = [A[i] for i in range(N) if i not in T]
        ns = nullspace(rows_out, len(A[0])) if rows_out else [[F(int(a == b)) for a in range(len(A[0]))] for b in range(len(A[0]))]
        for om in ns: span.append(matvec(A, om))
    span_rank = rank(span) if span else 0
    # also: every label must be active in some clique-supported outcome
    covered = set(i for v in span for i in range(N) if v[i] != 0)
    return {"W_rank": W_rank, "clique_span_rank": span_rank, "n_max_cliques": len(cliques),
            "uncovered_labels": sorted(set(range(N)) - covered),
            "impossible": span_rank < W_rank or len(covered) < N}

def run(assign, tag, do_reverse=True):
    out = {"faithful": faithful(assign), "unextendible": unextendible(assign)}
    # exact global orthogonality via full tensors (128-dim)
    T = [kron_state(assign, i, range(Q)) for i in range(N)]
    out["orthogonal"] = all(sum(a*b for a, b in zip(T[i], T[j])) == 0 for i, j in itertools.combinations(range(N), 2))
    cuts = {}
    for m, n in itertools.combinations(range(Q), 2):
        key = f"{m+1}{n+1}"
        r = {"5to2": five_to_two(assign, [m, n])}
        if do_reverse:
            r["2to5"] = two_to_five(assign, [m, n])
            r["control_span_test_5to2"] = two_to_five(assign, [c for c in range(Q) if c not in (m, n)])
        cuts[key] = r
    out["cuts"] = cuts
    return out

def random_assign(rng, B=12):
    while True:
        a = [{k: (rng.randint(-B, B), rng.randint(-B, B)) for k in SYMS[c]} for c in range(Q)]
        if faithful(a): return a

if __name__ == "__main__":
    nrand = int(sys.argv[1]) if len(sys.argv) > 1 else 50
    print("transcription identical to sweep's proof.md table:", SAME_AS_SWEEP)
    cert = json.load(open("../certificate.json"))
    ours = [{int(k): tuple(v) for k, v in col.items()} for col in cert["axes"]]
    R = run(ours, "ours")
    print("OURS faithful/unext/orth:", R["faithful"], R["unextendible"], R["orthogonal"])
    for k, r in R["cuts"].items():
        a, b = r["5to2"], r["2to5"]
        print(f" cut {{{k[0]},{k[1]}}}: 5->2 ok={a['ok']} rho={a['rho']:.4f}"
              + (f" min_slack={float(F(a['min_slack'])):.3g} outcomes={a['n_outcomes']}" if a['ok'] else f" certInfeas={a.get('certified_infeasible')}")
              + f" | 2->5 impossible={b['impossible']} (W={b['W_rank']}, span={b['clique_span_rank']}, uncovered={len(b['uncovered_labels'])})"
              + f" | control(5-sender span test) refutes={r['control_span_test_5to2']['impossible']} W={r['control_span_test_5to2']['W_rank']} span={r['control_span_test_5to2']['clique_span_rank']} tri={a['R_has_triangle']}")
    json.dump(R, open("ours_results.json", "w"), indent=1, default=str)
    rng = random.Random(20261220)
    tally = {}
    rows = []
    for t in range(nrand):
        a = random_assign(rng)
        assert unextendible(a)
        Rr = run(a, f"rand{t}", do_reverse=(t < 10))
        nok = sum(r["5to2"]["ok"] for r in Rr["cuts"].values())
        ninf = sum(bool(r["5to2"].get("certified_infeasible")) for r in Rr["cuts"].values())
        rev = sum(r["2to5"]["impossible"] for r in Rr["cuts"].values() if "2to5" in r)
        rows.append({"trial": t, "assign": a, "cuts_5to2_ok": nok, "cuts_5to2_certified_infeasible": ninf,
                     "cuts_2to5_certified_impossible": rev if t < 10 else None})
        print(f" random {t}: 5->2 protocol on {nok}/21 cuts, certified infeasible on {ninf}/21"
              + (f"; 2->5 certified impossible on {rev}/21" if t < 10 else ""))
    json.dump(rows, open("random_results.json", "w"), indent=1, default=str)
