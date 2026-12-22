"""Exact checks of the steady states and stability statements (needs sympy).

Everything is built from the nine equations (2) and the three totals (3) of the paper. For each
example the program checks: positive steady state, stated totals, and the Routh-Hurwitz test for
the six eigenvalues that belong to the conservation class. No rounding is involved.
"""
import sympy as sp
from sympy.polys.matrices import DomainMatrix

x = sp.symbols('x1:10'); k = sp.symbols('k1:11')
x1, x2, x3, x4, x5, x6, x7, x8, x9 = x
k1, k2, k3, k4, k5, k6, k7, k8, k9, k10 = k
F = sp.Matrix([
    -k1*x1*x2 + k2*x3 + k10*x9,
    -k1*x1*x2 + k2*x3 + k4*x4,
    k1*x1*x2 - (k2 + k3)*x3,
    k3*x3 - k4*x4,
    k4*x4 - k5*x5*x6 + k6*x7,
    -k5*x5*x6 - k8*x8*x6 + (k6 + k7)*x7 + (k9 + k10)*x9,
    k5*x5*x6 - (k6 + k7)*x7,
    k7*x7 - k8*x6*x8 + k9*x9,
    k8*x6*x8 - (k9 + k10)*x9])
JAC = F.jacobian(x)
totals = (x2 + x3 + x4, x6 + x7 + x9, x1 + x3 + x4 + x5 + x7 + x8 + x9)
for t in totals:   # conserved
    assert sp.expand((sp.Matrix([t]).jacobian(x) * F)[0]) == 0


def need(ok, what):
    if not ok:
        raise SystemExit('FAIL: ' + what)


def exact(M):
    """The matrix over the field of rational numbers, or of rational functions in one variable."""
    return DomainMatrix.from_Matrix(M).to_field()


def charpoly(A):
    D = exact(A)
    return [D.domain.to_sympy(c) for c in D.charpoly()]


def hurwitz(c):
    n = len(c) - 1
    H = sp.Matrix(n, n, lambda i, j: c[2*(i+1)-(j+1)] if 0 <= 2*(i+1)-(j+1) <= n else 0)
    out = []
    for m in range(1, n + 1):
        D = exact(H[:m, :m]); out.append(sp.factor(D.domain.to_sympy(D.det())))
    return out


def reduced(rates, state):
    """Characteristic polynomial on the class: the 9x9 one divided by z^3."""
    sub = dict(zip(k, rates)); sub.update(zip(x, state))
    need(all(sp.cancel(e.subs(sub)) == 0 for e in F), 'steady state')
    c = charpoly(JAC.subs(sub).applyfunc(sp.cancel))
    need(c[7:] == [0, 0, 0], 'three zero eigenvalues')
    return c[:7], [sp.cancel(t.subs(sub)) for t in totals]


R = sp.Rational
def rat(s): return [R(t) for t in s.split()]


def example(name, rates, state, tot):
    rates, state, tot = rat(rates), rat(state), rat(tot)
    need(all(s > 0 for s in state), 'positive')
    c, T = reduced(rates, state)
    need(T == tot, 'totals')
    H = hurwitz(c)
    need(all(h > 0 for h in H), 'Hurwitz')
    print(f'{name}: positive steady state with totals {", ".join(map(str, T))}, all six Hurwitz determinants positive: STABLE')


def families():
    t = sp.symbols('t', positive=True)
    # Theorem A: u = 1/t
    c, _ = reduced([300*t] + rat('1 1/2 1/10 7500 1 1/2 101/6 1 100'), [1/t] + rat('1/100 2 10 2/5 1/1000 2 60 1/100'))
    H = hurwitz(c); need(c[6].subs(t, 1) > 0 and sp.Poly(c[6], t).count_roots(0) == 0, 'last coefficient')
    for h in H[:4]:
        need(sp.Poly(h, t).count_roots(0) == 0 and h.subs(t, 1) > 0, 'first four')
    p = sp.Poly(H[4], t); need(p.count_roots(0) == 1, 'fifth determinant has one positive root')
    need(p.eval(0) > 0 and p.eval(R(100)) < 0, 'sign change')
    lo, hi = 1/R('0.07273570772296'), 1/R('0.07273570772295')
    need(p.eval(lo) > 0 > p.eval(hi), 'crossing')
    print('Family of Theorem A: stable for every u > u*, unstable for every u < u*, with 0.07273570772295 < u* < 0.07273570772296')
    # Theorem B: parameter q = flux in (0,4), K = 2q + k is increasing in q
    q = sp.symbols('q', positive=True); P, S = R(2063, 450), R(6029, 225)
    f = P - R(1009, 900)*q; A = R(2809, 900)*q + R(322, 900)*q/f; kk = sp.cancel(2*q/(S - A))
    need(sp.cancel(A.subs(q, 4) - S) == 0, 'limit flux 4')
    state = [2*q/kk, kk, q, q, 19*q/(900*f), f, 10*q/9, 101*q/(300*f), q/100]
    c, T = reduced(rat('1 1 1 1 100 1 9/10 3 1 100'), [sp.cancel(s) for s in state])
    need(sp.cancel(T[1] - P) == 0 and sp.cancel(T[2] - S) == 0, 'totals'); K = T[0]
    def roots(e):   # zeros and poles in the open interval (0,4)
        n, d = sp.fraction(sp.together(e)); out = []
        for u in (n, d):
            u = sp.Poly(u, q); m = u.count_roots(0, 4)
            out.append(m - (u.eval(0) == 0) - (u.eval(4) == 0))
        return out
    H = hurwitz(c)
    for h in H[:4] + [c[6]]:
        need(roots(h) == [0, 0] and h.subs(q, 1) > 0, 'positive on (0,4)')
    need(roots(H[4]) == [1, 0], 'fifth determinant changes sign once')
    a, b = R('3.98511422417729536'), R('3.98511422417729538')
    need(H[4].subs(q, a) > 0 > H[4].subs(q, b), 'bracket')
    Ka, Kb = K.subs(q, a), K.subs(q, b)
    need(R('11.69663268941') < Ka < Kb < R('11.69663268942'), 'K_c')
    print('Theorem B totals: stable for K < K_c, unstable for every K > K_c, with K_c =', sp.N(Ka, 15))


if __name__ == '__main__':
    example('Example 1', '1 1 9/10 3/5 180 3/5 3/2 2 3/5 180', '76/21 7/5 8/3 4 7/6 2/125 8/5 301/4 1/75', '121/15 611/375 61821/700')
    f = R(30511, 500000); q = R(200)
    st = [R(4, 3), R(300), q, q, 19*q/(900*f), f, 10*q/9, 101*q/(300*f), q/100]
    example('Table 1 rates', '1 1 1 1 100 1 9/10 3 1 100', ' '.join(map(str, st)), '700 1009274599/4500000 164592310/91533')
    example('u = 37/500', '150000/37 1 1/2 1/10 7500 1 1/2 101/6 1 100', '37/500 1/100 2 10 2/5 1/1000 2 60 1/100', '1201/100 2011/1000 18621/250')
    families()
    print('PASS')
