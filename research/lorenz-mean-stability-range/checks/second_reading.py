"""Second reading of Theorem B, written for this page. It shares no code with check_B.py, check_Bplus.py
or the referees' programs. Only exact rational arithmetic is used.

Part 1. Starting from the vector field, solve the linear system for V, Lambda and Theta in
    Lambda*phi^2 - Theta*(phi')^2 - LV = S          (identity (5) of proof.md)
over the field Q(beta, sigma, q), for every even quartic V. There are 25 equations and 20 unknowns. The result:
V is unique (up to a constant) and exists if and only if two conditions hold. They are compared with (E1), (E3), and Lambda
and Theta with the formulas of proof.md.

Part 2. For each cell of the multiplier table, solve the two conditions for H and p, and prove the four strict inequalities (7)
with Bernstein coefficients in exact integers on boxes that are halved until all coefficients are >= 0.

Usage: python3 second_reading.py            cells 14, 15, 16, the ranges (f), (g), (h)
       python3 second_reading.py all        all 16 cells
       python3 second_reading.py 8 9        the listed cells
       python3 second_reading.py bad        wrong inputs, all of which must be rejected
"""
import sys, time
from math import comb, gcd
import numpy as np
from sympy import symbols, Poly, expand, diff, QQ, Rational as Q, factor_list, fraction, together, cancel, S as SS
from sympy.polys.matrices import DomainMatrix

T0 = time.time()
b, s, q = symbols('b s q', positive=True)
X, D, W = symbols('X D W')
K, M, H, P, R = symbols('kappa mu H P R')
m, x, pp, t = symbols('m x p t')


def derive():
    u, Y, Z = X**2 - 1, X + D, 1 - W
    fx, fy, fz = s*(Y - X), (q + 1)*X - Y - q*X*Z, b*(X*Y - Z)
    L = lambda f: expand(diff(f, X)*fx + diff(f, D)*(fy - fx) - diff(f, W)*fz)
    phi = expand(u + 2*s/b*W)
    p1 = L(phi)
    p2 = L(p1)
    d = 2*s - b
    F = p2 + K*p1 + M*phi
    S = expand(F**2 + 2*b*d*F*(P*W**2 + R*D**2) + d**2*H*(q*W**2 + b*D**2)*(q*W**2 + D**2))
    mons = [(i, j, k) for i in range(5) for j in range(5) for k in range(5) if 0 < i+j+k <= 4 and (i+j) % 2 == 0]
    cols = [expand(phi**2), expand(-p1**2)] + [-L(X**i*D**j*W**k) for i, j, k in mons]
    pc = [Poly(c, X, D, W).as_dict() for c in cols]
    Sd = {k: Poly(c, K, M, H, P, R).as_dict() for k, c in Poly(S, X, D, W).as_dict().items()}
    rows = sorted(set().union(*pc, Sd))
    mult = sorted(set().union(*Sd.values()))
    F0 = QQ.frac_field(b, s, q)
    ent = lambda v: F0.from_sympy(together(v)) if v != 0 else F0.zero
    A = DomainMatrix([[ent(c.get(r, SS.Zero)) for c in pc] + [ent(Sd.get(r, {}).get(k, SS.Zero)) for k in mult]
                      for r in rows], (len(rows), len(cols)+len(mult)), F0)
    rr, piv = A.rref()
    n = len(cols)
    assert piv[:n] == tuple(range(n)), 'V is not unique'
    mv = [K**i*M**j*H**k*P**l*R**e for i, j, k, l, e in mult]
    row = lambda i: sum(F0.to_sympy(rr[i, n+j].element)*mv[j] for j in range(len(mv)))
    conds = [row(i) for i, c in enumerate(piv) if c >= n]
    assert len(conds) == 2
    return row(0), row(1), conds


def paper():
    """Formulas (E1), (E3), Lambda and Theta as printed in proof.md."""
    d, k, N = 2*s - b, K - 2*s, b + s + 1
    E1 = 12*q*s**3*d - b*q*d*H*(2*b**2+b*q+b*s+9*b+2*q*s+q-7*s+7) + 2*b*s*P*(2*b*k*(b-s+1)+M*(b-4*s-2)) \
        + 2*b*q*s*R*(4*(b-2*s)*(b-s+1)+3*(M-2*s*k))
    E3 = -q*d*H*(3*b*q-b*s+5*b+q*s-2*q+4*s+4) - 2*s*P*(4*b*(s+1)*k-M*(3*b-2*s+4)) \
        + 4*q*s*R*(3*b*k-3*M+2*(s+1)*(b-2*s))
    e = b + 1 - s
    Th = 2*M - K**2 - 2*b*s*q/N + b**2*R*(M+4*s*(s+1))*((s+1)*N+q*e)/(2*s**2*(s+1)*N) \
        + b*M*P*((s+1)*N*(b*(2*s-1)+2*s*(s+1))-b*q*e)/(2*q*s**2*(s+1)*N) \
        + b*H*(q**2*b*(b-1)*e+q*(s+1)*(3*b**3+b**2*(3*s+8)+b*(2*s**2-s+5)+2*s*(s+1)**2)
               + 2*b*(s+1)**2*N*(b+s+3))/(4*s**2*(s+1)*N)
    return M**2 + 2*b**2*M*P + b**2*q**2*H, Th, E1, E3


def compare(lam, th, conds):
    """Solve the two derived conditions for H and P, and check that the printed ones, Lambda and Theta agree with that solution."""
    l2, t2, E1, E3 = paper()
    A, B = [Poly(together(c).as_numer_denom()[0], H, P) for c in conds]
    c = lambda f, i, j: f.coeff_monomial(H**i*P**j)
    det = expand(c(A,1,0)*c(B,0,1)-c(A,0,1)*c(B,1,0))
    h = expand(c(A,0,1)*c(B,0,0)-c(B,0,1)*c(A,0,0))
    p = expand(c(B,1,0)*c(A,0,0)-c(A,1,0)*c(B,0,0))
    zero = lambda f: expand(together(f).as_numer_denom()[0].subs({H: h/det, P: p/det}).together().as_numer_denom()[0]) == 0
    ok = expand(lam - l2) == 0
    for f in (E1, E3, th - t2):
        ok = zero(f) and ok
    return ok


r0 = -2*(b+1)/(b+6)
r1 = -(Q(38, 100) + Q(166, 1000)*b)
r2 = -(Q(3, 4) + b/10)
# number: (beta low, beta high or None, m low, m high, a, c, rho)
CELLS = {
    1: (Q(1, 10), None, 0, 1, 1, Q(1, 2), r0), 2: (Q(1, 5), None, 0, Q(7, 5), 1, Q(1, 2), r0),
    3: (Q(1, 3), 40, 0, 2, 1, Q(1, 2), r0), 4: (1, 4, 0, 12, 0, 1, r0),
    5: (Q(1, 10), Q(1, 4), 0, Q(7, 5), Q(1, 2), 1, r0), 6: (Q(1, 10), Q(3, 20), Q(7, 5), 15, Q(1, 2), 3, r1),
    7: (Q(3, 20), Q(1, 3), Q(7, 5), 15, Q(1, 2), Q(5, 2), r1), 8: (Q(1, 3), Q(8, 3), Q(7, 5), 15, 0, 2, r1),
    9: (Q(8, 3), Q(8, 3), 0, Q(169, 11), 0, 1, -Q(816, 1000)), 10: (38, 75, 0, 2, -Q(1, 2), -Q(3, 4), -Q(5, 2)),
    11: (70, 190, 0, 2, -Q(1, 2), -Q(3, 4), SS(-6)), 12: (188, 307, 0, 2, -Q(1, 2), -Q(3, 4), SS(-10)),
    13: (306, 500, 0, 2, -Q(1, 2), -Q(3, 4), -Q(29, 2)), 14: (6, 10, 0, 7, Q(1, 2), 0, r2),
    15: (10, 20, 0, 5, Q(1, 2), 0, r2), 16: (20, 40, 0, 4, Q(1, 2), 0, -(1 + 2*b/25))}


def quantities(cell, th, conds, shift=0):
    """The four quantities of (7) as reduced fractions in (beta, m, x). At beta = 8/3 (cell 9) in (m, x)."""
    lo, hi, _, _, a, c, rho = cell
    bb = SS(lo) if lo == hi else b
    sig = (b+1)*(m+1)
    n = (b+1)*m
    qH = (sig+1)*(sig+b+1)/n
    om2 = 2*sig*b*(sig+1)/n
    sub = {K: -2*sig*a*(1-x), M: om2*(1+c*(1-x)), R: rho*m/b + shift, P: pp*x*qH}
    put = lambda f: together(f.subs(sub).subs({s: sig, q: x*qH}).subs(b, bb))
    A, B = [Poly(put(k).as_numer_denom()[0], H, pp) for k in conds]
    cf = lambda f, i, j: f.coeff_monomial(H**i*pp**j)
    det = cf(A,1,0)*cf(B,0,1)-cf(A,0,1)*cf(B,1,0)
    h = cancel((cf(A,0,1)*cf(B,0,0)-cf(B,0,1)*cf(A,0,0))/det)
    p = cancel((cf(B,1,0)*cf(A,0,0)-cf(A,1,0)*cf(B,0,0))/det)
    lam = M**2 + 2*b**2*M*P + b**2*q**2*H
    G = cancel(together(put(om2*th - lam).subs({H: h, pp: p})))
    G = cancel(G/(1-x))
    rr = (rho*m/b + shift).subs(b, bb)
    return h, p, [('H', h), ('H-(beta p)^2', cancel(h-bb**2*p**2)), ('H-beta R^2', cancel(h-bb*rr**2)), ('G', G)]


def bern(A):
    """Power coefficients on [0,1]^k to Bernstein coefficients (scaled to integers by a common positive factor)."""
    for ax in range(A.ndim):
        n = A.shape[ax]-1
        L = 1
        for i in range(n+1):
            L = L*comb(n, i)//gcd(L, comb(n, i))
        A = np.moveaxis(A, ax, 0)
        A = np.array([sum(comb(j, i)*(L//comb(n, i))*A[i] for i in range(j+1)) for j in range(n+1)], dtype=object)
        A = np.moveaxis(A, 0, ax)
    return A


def split(A, ax):
    """de Casteljau at the midpoint, multiplied by 2^n so that the entries stay integers."""
    A = np.moveaxis(A, ax, 0)
    n = A.shape[0]-1
    cur, left, right = [A[i] for i in range(n+1)], [], []
    for r in range(n+1):
        left.append(cur[0]*2**(n-r))
        right.append(cur[-1]*2**(n-r))
        cur = [cur[i]+cur[i+1] for i in range(len(cur)-1)]
    return [np.moveaxis(np.array(z, dtype=object), 0, ax) for z in (left, right[::-1])]


def positive(A, sign, open0, limit=300):
    """True with the number of boxes if sign*A > 0 is proved on the unit box, else False. The axes in open0 are half-open: there
    the face at 0 does not belong to the cell. A point of the cell lies in the relative interior of a face of its box. If all
    coefficients are >= 0, the polynomial is positive there as soon as one corner of that face has a positive value. The corners
    that are at the upper end of every axis on which the box touches an open face are enough, and those are tested."""
    todo, boxes = [(sign*A, frozenset(open0))], 0
    while todo:
        B, touch = todo.pop()
        boxes += 1
        need = B[np.ix_(*[[-1] if a in touch else [0, -1] for a in range(B.ndim)])]
        if (need <= 0).any() or (B[np.ix_(*[[0, -1]]*B.ndim)] < 0).any() or boxes > limit:
            return False, boxes
        if (B >= 0).all():
            continue
        # split along the axis with the largest variation of the coefficients
        size = [max(abs(int(v)) for v in np.diff(B, axis=a).flat) if B.shape[a] > 1 else -1 for a in range(B.ndim)]
        a = size.index(max(size))
        lo, up = split(B, a)
        todo += [(up, touch - {a}), (lo, touch)]
    return True, boxes


def one_sign(f, cell):
    """Prove that every irreducible factor of f has one strict sign on the cell (m > 0, 0 < x <= 1). Return the sign of f."""
    lo, hi, ml, mh, *_ = cell
    c, fs = factor_list(f)
    sg, boxes = (1 if c > 0 else -1), 0
    for g, e in fs:
        if g in (m, x, b):
            continue                                # positive on the cell
        v = ([] if lo == hi else [b]) + [m, x]
        G = Poly(g, *v)
        if lo != hi:
            n = G.degree(b)
            if hi is None:                          # beta = lo/t with 0 < t <= 1
                G = Poly(expand(sum(k*lo**i*t**(n-i)*m**j*x**l for (i, j, l), k in G.terms())), t, m, x)
                w = t
            else:
                G = Poly(expand(G.as_expr().subs(b, lo+(hi-lo)*b)), b, m, x)
                w = b
            G = Poly(expand(G.as_expr().subs(m, ml+(mh-ml)*m)), w, m, x)
        else:
            G = Poly(expand(G.as_expr().subs(m, ml+(mh-ml)*m)), m, x)
        if hi is None:                              # t > 0, so powers of t may be removed
            k = min(i[0] for i in G.monoms())
            assert k == 0
        G = G.clear_denoms()[1]
        A = np.zeros([k+1 for k in G.degree_list()], dtype=object)
        for i, k in G.terms():
            A[i] = int(k)
        A = bern(A)
        s0 = 1 if A.flat[-1] > 0 else -1             # sign at the upper corner, which belongs to the cell
        k = A.ndim
        ok, k = positive(A, s0, [k-1] + ([k-2] if ml == 0 else []) + ([0] if hi is None else []))
        boxes += k
        if not ok:
            return 0, boxes
        sg *= s0**e
    return sg, boxes


def cell_check(no, th, conds, cell=None, shift=0, quiet=False):
    cell = cell or CELLS[no]
    h, p, qs = quantities(cell, th, conds, shift)
    good, boxes = True, 0
    for name, f in qs:
        nu, de = fraction(together(f))
        s1, k1 = one_sign(nu, cell)
        s2, k2 = one_sign(de, cell)
        boxes += k1+k2
        if s1*s2 != 1:
            good = False
            if not quiet:
                print('   ', name, 'NOT PROVED')
            break
    if not quiet:
        print(f'cell {no}: {"four strict inequalities PROVED" if good else "FAILED"}, {boxes} boxes, {time.time()-T0:.0f} s', flush=True)
    return good


if __name__ == '__main__':
    arg = sys.argv[1:]
    lam, th, conds = derive()
    same = compare(lam, th, conds)
    print('identity (5): V exists exactly under two conditions; they, Lambda and Theta match proof.md:', same)
    if arg == ['bad']:
        res = {'Theta with the term 2 mu changed to 3 mu': compare(lam, th + M, conds),
               'cell 14 with sigma up to 26(beta+1)': cell_check(14, th, conds, (6, 10, 0, 25, Q(1, 2), 0, r2), quiet=True),
               'cell 14 with R = 0': cell_check(14, th, conds, (6, 10, 0, 7, Q(1, 2), 0, SS(0)), quiet=True),
               'cell 16 with 20 <= beta <= 400': cell_check(16, th, conds, (20, 400, 0, 4, Q(1, 2), 0, -(1+2*b/25)), quiet=True)}
        for k, v in res.items():
            print('wrong input:', k, '->', 'ACCEPTED (this is a failure)' if v else 'rejected')
        sys.exit(1 if any(res.values()) or not same else 0)
    todo = list(CELLS) if arg == ['all'] else [int(a) for a in arg] or [14, 15, 16]
    ok = all([cell_check(k, th, conds) for k in todo]) and same
    print('SECOND READING PASSED for cells' if ok else 'SECOND READING FAILED for cells', *todo)
    sys.exit(0 if ok else 1)
