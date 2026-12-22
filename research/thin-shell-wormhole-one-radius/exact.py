"""Rational cross-check from the explicit 2018 potential. Run with python3 -I."""
from fractions import Fraction as F
from math import factorial


def product(a, b):
    """Truncated ordinary power series, low order first."""
    return [sum(a[i]*b[n-i] for i in range(n+1)) for n in range(len(a))]


def quotient(a, b):
    c = []
    for n, value in enumerate(a):
        c.append((value-sum(b[i]*c[n-i] for i in range(1, n+1)))/b[0])
    return c


def potential(u, v, b, order=2, k=0, ell=0, c=0):
    # x = r/a - 1, a = equilibrium radius.  Compactnesses are 2m_i/a.
    u, v, b = map(F, (u, v, b))
    alpha, delta = 1-u*u, 1-v*v
    f, g = [[F(1)-m]+[(-1)**(n+1)*m for n in range(1, order+1)]
            for m in (alpha, delta)]
    # Density S=4*pi*a*sigma and pressure P=4*pi*a*p, 2018 (12)-(13).
    S = [-u-v]
    P0 = (alpha/(2*u)+delta/(2*v)-S[0])/2
    for n in range(order):
        if n == 0:
            pn = P0
        else:
            pn = b*S[n]+4*(-1)**n + k*(n == 2) + ell*(n == 3)
            pn += c*sum(S[i]*S[n-i] for i in range(1, n))
        # (1+x) dS/dx = -2(S+P)
        S.append(-((n+2)*S[n]+2*pn)/(n+1))
    W = [S[0]]+[S[i]+S[i-1] for i in range(1, order+1)]
    W2 = product(W, W)
    diff = [a-d for a, d in zip(f, g)]
    ratio = quotient(product(diff, diff), W2)
    # 2018 (17), W=4*pi*r*sigma
    V = [(2*(a+d)-w-q)/8 for a, d, w, q in zip(f, g, W2, ratio)]
    assert all(isinstance(x, F) for x in V)
    assert V[:2] == [0, 0]
    return V


def check(u, v, b):
    V = potential(u, v, b)
    D = (u+v)*(1-3*u*v)/(2*u*v)
    H = (u**-3+v**-3+3*(u+v))/4
    assert (1/u+1/v)*2*V[2] == 8-H+2*b*D
    return 2*V[2]


def main():
    # Polynomial identity test after clearing denominators, see PROOF.md.
    for i in range(1, 12):
        for j in range(1, 12):
            for b in (0, 1):
                check(F(i, 12), F(j, 11), b)
    print("Explicit potential vs curvature identity: 11 x 11 x 2 exact evaluations passed")
    # Sample witnesses, deliberately including coefficient zeros and near horizons.
    points = {F(i, 12) for i in range(1, 13)} | {F(1, 1000), F(999, 1000), F(4, 9)}
    counts = [0, 0, 0]
    for u in sorted(points-{1}):
        for v in sorted(points):
            intercept = check(u, v, 0)
            slope = check(u, v, 1)-intercept
            assert slope == 1-3*u*v
            counts[1+(slope > 0)-(slope < 0)] += 1
            if slope == 0:
                assert intercept >= 0 and (intercept == 0) == (u == F(1, 3) and v == 1)
                if intercept == 0:
                    continue
                witness = F(1)
            else:
                root = -intercept/slope
                assert check(u, v, root) == 0
                witness = max(0, root)+1 if slope > 0 else root/2
            assert witness > 0 and check(u, v, witness) > 0
    print("Grid cases by negative, zero, positive slope:", counts)
    print("u=1/12, v=1, b=1 gives a^2 V'' =", check(F(1, 12), F(1), 1))
    for b in (0, 1, 4, 5, 6, 100):
        V = potential(F(1, 3), 1, b, 4)
        assert V[2] == 0 and V[3] == F(10-2*b, 3)
        if b == 5:
            assert V[4] == F(-17, 2)
        print("flat endpoint b=%3d, derivatives 0..4:" % b,
              ", ".join(str(factorial(n)*z) for n, z in enumerate(V)))
        for c in (-100, 17):
            assert potential(F(1, 3), 1, b, 4, c=c) == V
        assert potential(F(1, 3), 1, b, 4, k=3)[3] == V[3]-F(1, 2)
        assert potential(F(1, 3), 1, b, 4, ell=-80)[4] == V[4]+10
    print("Nonlinear density and changed radial terms checked")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O to enable the assertions")
    main()
