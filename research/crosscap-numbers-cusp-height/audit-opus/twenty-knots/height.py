"""Referee's own verified cusp height. Shares no code or certificate data with the
author. Input: KnotInfo PD codes. Gluing/completeness equations in log form (SnapPy
'log' rows: edges = 2 pi i, meridian = 0), Krawczyk test in Arb; horoball separation by
Penner lambda lengths. Output per knot: rigorous [lo,hi] for the maximal height."""
import sys, json, csv, math
from multiprocessing import Pool
import snappy
from flint import arb, acb, acb_mat, ctx
from database_knotinfo import link_list
ctx.prec = 420
ROWS = {r['name']: r for r in link_list()[1:]}
R = arb(2)**-300
BOX = acb(arb(0, R), arb(0, R))
PI = arb.pi()

def shapes(M):
    n = M.num_tetrahedra()
    eq = [list(r) for r in M.gluing_equations(form='log')]
    # columns: log z, log 1/(1-z), log (z-1)/z
    assert len(eq) == n + 2
    use = eq[:n-1] + [eq[n]]
    rhs = [acb(0, 2*PI)]*(n-1) + [acb(0)]
    # edge rows must sum to (2,2,2,...): so the dropped edge equation follows
    assert all(sum(r[k] for r in eq[:n]) == 2 for k in range(3*n))
    def L(z):
        return [z.log(), -(1-z).log(), ((z-1)/z).log()]
    def F(z):
        l = [L(w) for w in z]
        return [sum((r[3*i+k]*l[i][k] for i in range(n) for k in range(3) if r[3*i+k]), acb(0)) - c
                for r, c in zip(use, rhs)]
    def J(z):
        d = [(1/w, 1/(1-w), 1/(w*(w-1))) for w in z]
        return acb_mat([[sum((r[3*i+k]*d[i][k] for k in range(3)), acb(0)) for i in range(n)] for r in use])
    z = [acb(complex(w)) for w in M.tetrahedra_shapes('rect')]
    if min(float(w.imag) for w in z) < 1e-6: return None
    for _ in range(9):
        s = J(z).solve(acb_mat([[x] for x in F(z)]))
        z = [(z[i]-s[i, 0]).mid() for i in range(n)]
    B = J(z).inv().mid()
    box = [w + BOX for w in z]
    f = B*acb_mat([[x] for x in F(z)])
    E = B*J(box)
    for i in range(n):
        q = sum((abs(E[i, j]-(1 if i == j else 0)) for j in range(n)), arb(0))
        # square box radius R => modulus <= sqrt2 R
        if not abs(f[i, 0]) + q*arb(2).sqrt()*R < R: return None
    if not all(w.imag > 0 for w in box): return None
    return box

def perm_even(p):
    return sum(p[i] > p[j] for i in range(4) for j in range(i+1, 4)) % 2 == 0

def height(M):
    z = shapes(M)
    if z is None: return None
    n = len(z)
    P = [(w, 1/(1-w), (w-1)/w) for w in z]
    cls = {frozenset(e): k for k, es in enumerate([((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]) for e in es}
    glue = M._get_tetrahedra_gluing_data()
    _, per = M._get_cusp_indices_and_peripheral_curve_data()
    def local(t, v):
        a, b, c = [x for x in range(4) if x != v]
        if not perm_even((v, a, b, c)): b, c = c, b
        return {a: acb(0), b: acb(1), c: P[t][cls[frozenset((v, a))]]}
    pos = {(0, 0): local(0, 0)}; todo = [(0, 0)]
    while todo:
        t, v = todo.pop(0)
        X = pos[t, v]
        for f in X:
            u, p = glue[t][0][f], glue[t][1][f]
            k = (u, p[v])
            if k in pos: continue
            Y = local(*k); a, b = [x for x in X if x != f]
            s = (X[b]-X[a])/(Y[p[b]]-Y[p[a]])
            pos[k] = {x: X[a]+s*(y-Y[p[a]]) for x, y in Y.items()}
            todo.append(k)
    assert len(pos) == 4*n
    per_t = [acb(0), acb(0)]
    for (t, v), X in pos.items():
        for f in X:
            u, p = glue[t][0][f], glue[t][1][f]
            Y = pos[u, p[v]]; a, b = [x for x in X if x != f]
            d, d2 = X[a]-Y[p[a]], X[b]-Y[p[b]]
            assert (d-d2).contains(0) and abs(d-d2) < arb(2)**-60   # translation holonomy
            for q in (0, 1):
                w = per[4*t+2*q][4*v+f]
                w2 = per[4*u+2*q][4*p[v]+p[f]]
                assert w == -w2
                per_t[q] += d*w/2
    m, l = per_t
    A = abs((m.conjugate()*l).imag)
    A0 = arb(0)
    for (t, v), X in pos.items():
        a, b, c = [x for x in range(4) if x != v]
        q = ((X[b]-X[a]).conjugate()*(X[c]-X[a])).imag
        A0 += abs(q)/2
    assert (A-A0).contains(0) and abs(A-A0) < A0/100     # (m,l) is a basis
    assert abs(m) > 0
    # largest scale before two horoballs meet along an edge: s^2 * l_v(w,j) l_w(v,j) = 1
    def side(t, v, a, b): return abs(pos[t, v][a]-pos[t, v][b])
    prods = []
    for t in range(n):
        for v in range(4):
            for w in range(v+1, 4):
                j = next(x for x in range(4) if x not in (v, w))
                prods.append(side(t, v, w, j)*side(t, w, v, j))
    top = max(prods, key=lambda x: float(x))
    hi = A/abs(m)/top.sqrt()                # rigorous for any edge
    s = (1-arb(2)**-40)/top.sqrt()
    if not all(s*s*p < 1 for p in prods): return None
    for t in range(n):
        for v in range(4):
            a, b, c = [x for x in range(4) if x != v]
            e = sorted([s*side(t, v, a, b), s*side(t, v, b, c), s*side(t, v, a, c)], key=float)
            K = s*s*abs(((pos[t, v][b]-pos[t, v][a]).conjugate()*(pos[t, v][c]-pos[t, v][a])).imag)/2
            circ = e[0]*e[1]*e[2]/(4*K)
            if circ < 1: continue
            if e[2]*e[2] > e[0]*e[0]+e[1]*e[1] and e[2] < 2: continue
            return None
    lo = s*A/abs(m)
    return lo, hi, n

def one(name):
    pd = json.loads(ROWS[name]['pd_notation'])
    snappy.set_rand_seed(20261222) if hasattr(snappy, 'set_rand_seed') else None
    M = snappy.Link([[x for x in c] for c in pd]).exterior()
    N = M.copy(); N.dehn_fill((1, 0))
    triv = N.fundamental_group().num_generators() == 0
    N = M.copy(); N.dehn_fill((0, 1)); lon = N.homology().betti_number() == 1   # 0-surgery has b1=1 only for the true longitude
    res = None
    for k in range(60):
        T = M.copy()
        if k: T.randomize()
        if k % 2 == 0:
            try: T.canonize()
            except Exception: pass
        try: res = height(T)
        except (ZeroDivisionError, ValueError): res = None
        if res: break
    if not res: return name, None, None, triv, lon, k
    lo, hi, n = res
    # outward-rounded decimals
    L = float((lo.lower()))*(1-1e-15); U = float(hi.upper())*(1+1e-15)
    g = 0
    for k2 in range(1, 20):
        if lo > 6*k2: g = k2          # H > 6k  =>  b1 >= k+2
        elif not hi < 6*k2: g = -99; break
    return name, L, U, triv, lon, k, n, g+2, str(lo.str(12)), float(M.volume())

if __name__ == '__main__':
    mode, out = sys.argv[1], sys.argv[2]
    if mode == 'ranges': names = [k for k, r in ROWS.items() if r['crosscap_number'].startswith('[')]
    elif mode == 'known': names = [k for k, r in ROWS.items() if r['crosscap_number'].isdigit() and r['volume'] not in ('', '0')]
    elif mode == '13a': names = [k for k in ROWS if k.startswith('13a_') and ROWS[k]['volume'] not in ('', '0')]
    else: names = mode.split(',')
    with Pool(6) as p, open(out, 'w') as f:
        w = csv.writer(f)
        w.writerow('knot lo hi pi1_fill_trivial longitude_ok tries tets bound lo12 vol'.split())
        for r in p.imap_unordered(one, names, 8):
            w.writerow(r); f.flush()
