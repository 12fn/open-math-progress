"""Independent referee numerics for upb-local-readable. Run from audit-opus/: ./venv/bin/python audit_b.py
Builds cyclic one-factorizations of K6 (n=5) and K8 (n=7) from the definition, random complex faithful
realizations, and tests the algebraic steps of the long-cycle lemma and condition (*)."""
import itertools, numpy as np
from scipy.optimize import minimize
rng = np.random.default_rng(2026)
INF = 'inf'

def cyclic(n):
    """column a: inf<->a, a-r<->a+r. returns list of dict partner maps, vertex labels 0..n-1 and n for inf"""
    cols = []
    for a in range(n):
        m = {a: n, n: a}
        for r in range(1, (n-1)//2+1):
            x, y = (a-r) % n, (a+r) % n; m[x] = y; m[y] = x
        assert len(m) == n+1
        cols.append(m)
    # one-factorization: every edge exactly once
    edges = [frozenset((v, m[v])) for m in cols for v in m]
    assert len(set(edges)) == (n+1)*n//2
    return cols

def realization(cols, n, rng, real=False):
    """u[r][c]: unit vector of row r at column c; partner gets the perpendicular."""
    u = [[None]*n for _ in range(n+1)]
    for c, m in enumerate(cols):
        done = set()
        for v in range(n+1):
            if v in done: continue
            w = m[v]
            z = rng.normal(size=2) + (0 if real else 1j*rng.normal(size=2)); z = z/np.linalg.norm(z)
            u[v][c] = z; u[w][c] = np.array([-np.conj(z[1]), np.conj(z[0])]); done |= {v, w}
    return u

def faithful_margin(u, n):
    """min over columns of min over non-partner pairs of |overlap| and of 1-|overlap| (distinct rays)."""
    mg = 1
    for c in range(n):
        for r, s in itertools.combinations(range(n+1), 2):
            o = abs(np.vdot(u[r][c], u[s][c]))
            if o > 1e-12: mg = min(mg, o, 1-o)
    return mg

def compress(u, n, ops):
    """C(T)_{rs} = prod_c <u_rc, O_c u_sc>, ops: dict col->2x2 (identity elsewhere)."""
    d = n+1; C = np.ones((d, d), complex)
    for c in range(n):
        O = ops.get(c, np.eye(2))
        U = np.array([u[r][c] for r in range(d)])          # d x 2
        C *= np.conj(U) @ O @ U.T
    return C

def full_states(u, n):
    W = []
    for r in range(n+1):
        v = np.array([1+0j])
        for c in range(n): v = np.kron(v, u[r][c])
        W.append(v)
    return np.array(W)

PX = np.array([[0, 1], [1, 0]], complex); PY = np.array([[0, -1j], [1j, 0]]); PZ = np.diag([1., -1]).astype(complex)
def bloch(v):
    v = np.asarray(v, float); v = v/np.linalg.norm(v); return v[0]*PX + v[1]*PY + v[2]*PZ

def comm_norm(u, n, i, j, xv, yv, t):
    X, Y = bloch(xv), bloch(yv); E = np.eye(2) + t*X
    A = compress(u, n, {i: X}); B = compress(u, n, {i: E, j: Y})
    return np.linalg.norm(A@B - B@A)

def min_comm(u, n, i, j, restarts=12):
    best = np.inf
    def f(p): return comm_norm(u, n, i, j, p[0:3], p[3:6], 0.5+0.5*np.tanh(p[6]))
    for _ in range(restarts):
        p0 = rng.normal(size=7)
        r = minimize(f, p0, method='Nelder-Mead', options={'maxiter': 4000, 'xatol': 1e-10, 'fatol': 1e-14})
        best = min(best, r.fun)
    # also t endpoints exactly 0 and 1
    for tt in (0.0, 1.0):
        g = lambda p: comm_norm(u, n, i, j, p[0:3], p[3:6], tt)
        for _ in range(4):
            r = minimize(g, rng.normal(size=6), method='Nelder-Mead', options={'maxiter': 3000})
            best = min(best, r.fun)
    return best

def cycles(m, J, n):
    seen = set(); out = []
    for v in range(n+1):
        if v in seen: continue
        cyc = [v]; seen.add(v); x = v; step = 0
        while True:
            x = (m if step % 2 == 0 else J)[x]; step += 1
            if x == v: break
            cyc.append(x); seen.add(x)
        out.append(len(cyc))
    return out

def main():
    for n in (5, 7):
        cols = cyclic(n)
        lens = {(i, j): cycles(cols[i], cols[j], n) for i, j in itertools.permutations(range(n), 2)}
        long_ok = all(max(v) >= 6 for v in lens.values())
        print(f"n={n}: every ordered column pair has a cycle of length>=6: {long_ok}; cycle types {sorted(set(tuple(sorted(v)) for v in lens.values()))}")
        for trial in range(3):
            u = realization(cols, n, rng, real=(trial == 0))
            W = full_states(u, n); G = W.conj() @ W.T
            orth = np.allclose(G, np.eye(n+1), atol=1e-10)
            # unextendibility via exact combinatorics: in each column a product factor kills at most one row
            # (distinct rays), so <= n rows killable < n+1. check distinct rays numerically:
            mg = faithful_margin(u, n)
            print(f"  trial {trial}: orthonormal={orth}, faithful margin={mg:.3f}")
            # support of A, B; at most one zero block of A
            i, j = 0, 1; m, J = cols[i], cols[j]
            X = bloch(rng.normal(size=3)); Y = bloch(rng.normal(size=3)); t = rng.uniform()
            A = compress(u, n, {i: X}); B = compress(u, n, {i: np.eye(2)+t*X, j: Y})
            # cross-check compress against explicit tensor
            def op_full(ops):
                M = np.array([[1+0j]])
                for c in range(n): M = np.kron(M, ops.get(c, np.eye(2)))
                return M
            Af = W.conj() @ op_full({i: X}) @ W.T
            assert np.allclose(A, Af)
            suppA = all(abs(A[r, s]) < 1e-12 for r in range(n+1) for s in range(n+1) if s not in (r, m[r]))
            suppB = all(abs(B[r, s]) < 1e-12 for r in range(n+1) for s in range(n+1) if s not in (r, m[r], J[r]))
            print(f"    support(A) in m: {suppA}; support(B) in m u J: {suppB}")
            # trace identity: if <u,Ev>=0 then e_u+e_v = 2(1-|<u,v>|^2) for trace-2 E
            uu = rng.normal(size=2)+1j*rng.normal(size=2); uu /= np.linalg.norm(uu)
            vv = rng.normal(size=2)+1j*rng.normal(size=2); vv /= np.linalg.norm(vv)
            # pick E = I + tX with <uu,E vv>=0 : solve for X direction numerically
            def h(p):
                E = np.eye(2)+0.9*bloch(p); return abs(np.vdot(uu, E@vv))
            best = min((minimize(h, rng.normal(size=3), method='Nelder-Mead', options={'fatol': 1e-15, 'xatol': 1e-12, 'maxiter': 5000}) for _ in range(10)), key=lambda r: r.fun)
            if best.fun < 1e-8:
                E = np.eye(2)+0.9*bloch(best.x)
                lhs = np.vdot(uu, E@uu).real + np.vdot(vv, E@vv).real; rhs = 2*(1-abs(np.vdot(uu, vv))**2)
                print(f"    trace identity check: {lhs:.10f} vs {rhs:.10f}")
            # (*) minimisation over X, Y, t for a few column pairs
            pairs = [(0, 1), (0, 2), (1, 0), (2, n-1)]
            mins = [min_comm(u, n, a, b, restarts=6) for a, b in pairs]
            print(f"    min ||[A,B]|| over X,Y,t for pairs {pairs}: {[f'{x:.2e}' for x in mins]}")
    # control: F_2^3 translation UPB with boundary.json data should give [A,B]=0 for the stated X, Y
    import json
    data = json.load(open("../certificates/boundary.json"))
    print("boundary.json loaded rows:", len(data))

def control_four_cycles():
    """Translation one-factorization on F_2^3 (7 columns, all four-cycles): random realizations still
    satisfy (*) generically, but the explicit construction in proof Sec. 7 can make [A,B]=0. We only check
    that our minimiser does detect near-zero commutators when they exist, using boundary.json."""
    import json
    rows = json.load(open("../certificates/boundary.json"))
    u = [[np.array(complex(a, 0) if False else 0) for a in r] for r in rows]
    n = len(rows[0]); d = len(rows)
    uu = [[np.array([c[0], c[1]], complex)/np.hypot(c[0], c[1]) for c in r] for r in rows]
    X = np.array([[0, -1j], [1j, 0]]); Y = np.diag([1., -1]).astype(complex)
    best = np.inf
    for i, j in itertools.permutations(range(n), 2):
        for t in (0.0, 0.3, 1.0):
            A = compress(uu, n, {i: X}); B = compress(uu, n, {i: np.eye(2)+t*X, j: Y})
            G = compress(uu, n, {})
            if not np.allclose(G, np.eye(d), atol=1e-9):
                raise SystemExit("boundary rows not orthonormal")
            best = min(best, np.linalg.norm(A@B-B@A))
    print(f"control (Sec.7 boundary UPB, stated X,Y): min ||[A,B]|| over column pairs/t = {best:.2e}  (expected ~0)")

if __name__ == "__main__":
    main(); control_four_cycles()
