"""Independent numerical integration and root finding. No symbolic series or imports from exact.py."""
from decimal import Decimal as D, getcontext

getcontext().prec = 76
ONE = D(1)


def shell(a, m2, b, nonlinear=0):
    # M=1, s=pi*sigma, p=pi*pressure. Use the static pressure and density.
    masses = (ONE, m2)
    z = [(1-2*m/a).sqrt() for m in masses]
    s0 = -sum(z)/(4*a)
    p0 = sum(m/(a*a*w) for m, w in zip(masses, z))/8-s0/2

    def rhs(r, s):
        p = p0 + b*(s-s0) + (1/r-1/a) + nonlinear*a*(s-s0)**2
        return -2*(s+p)/r

    def value(x, steps):
        # RK4 from a to r=a(1+x) in physical radius
        dr = a*x/steps
        s = s0
        for j in range(steps):
            r = a+j*dr
            k1 = rhs(r, s)
            k2 = rhs(r+dr/2, s+dr*k1/2)
            k3 = rhs(r+dr/2, s+dr*k2/2)
            k4 = rhs(r+dr, s+dr*k3)
            s += dr*(k1+2*k2+2*k3+k4)/6
        r = a*(1+x)
        f, g = [1-2*m/r for m in masses]
        # Solve sqrt(f-2V)+sqrt(g-2V)=-4*pi*r*sigma by bisection.
        def residual(V):
            return (f-2*V).sqrt()+(g-2*V).sqrt()+4*r*s
        lo, hi = -ONE, min(f, g)/4
        assert residual(lo) > 0 > residual(hi)
        for _ in range(232):
            mid = (lo+hi)/2
            if residual(mid) > 0:
                lo = mid
            else:
                hi = mid
        V = (lo+hi)/2
        assert abs(residual(V)) < D('1e-65')
        return V
    return value


def main():
    # label, equilibrium radius, second mass, response
    cases = [
        ("flat below", D('2.24'), D(0), 1),
        ("flat above", D('2.26'), D(0), 1),
        ("near horizon", D('2.001'), D('0.7'), 1),
        ("near horizon", D('2.001'), D('0.7'), 500),
        ("equal", D(3), ONE, 5),
        ("unequal D=0", D(8)/3, D(20)/27, 40),
        ("tiny mass", D('2.25'), D('1e-7'), 1),
        ("other heavier", D('6.8'), D(3), 1),
        ("far", D(1000), D(2), 1),
        ("far", D(1000), D(2), 10),
    ]
    print("Centered curvature in x=(r-a)/a. M=1. Last column from hand formula")
    print("case                 b        h=1e-6          h=1e-9          expected")
    for name, a, m, b in cases:
        V = shell(a, m, b)
        zero = V(D(0), 1)
        assert abs(zero) < D('1e-68')
        estimates = []
        for h in (D('1e-6'), D('1e-9')):
            estimates.append((V(h, 32)+V(-h, 32)-2*zero)/h**2)
        u, v = (1-2/a).sqrt(), (1-2*m/a).sqrt()
        ref = (8-(u**-3+v**-3+3*(u+v))/4)/(1/u+1/v)+b*(1-3*u*v)
        assert abs(estimates[-1]-ref) < D('1e-9')*max(ONE, abs(ref))
        assert estimates[-1]*ref > 0
        print(f"{name:17} {b:4}", *(f"{z:16.8E}" for z in estimates+[ref]))
    print("Flat endpoint. V(-h)/(-h)^n and V(h)/h^n")
    print("    b  nonlinear   n         h             left             right")
    for b, c, n, expected in [(1, 0, 3, D(8)/3), (6, 0, 3, -D(2)/3),
                              (5, 0, 4, -D(17)/2), (5, 13, 4, -D(17)/2)]:
        V = shell(D('2.25'), D(0), b, c)
        for h in (D('1e-4'), D('1e-6'), D('1e-8')):
            vals = [V(x, 32)/x**n for x in (-h, h)]
            for x, val in zip((-h, h), vals):
                assert abs(val-expected) < 200*h
                assert abs(val - V(x, 64)/x**n) < h/1000
            print(f"{b:5} {c:10} {n:3} {h:9.0E} {vals[0]:17.10f} {vals[1]:17.10f}")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O to enable the assertions")
    main()
