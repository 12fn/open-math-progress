"""Numerical cross-check of Section 2 in threshold.md. No proof relies on this."""
import mpmath as mp

mp.mp.dps = 44


def average(f):
    # Even integrands with a narrow peak near zero
    return mp.quad(f, [0, .01, .05, .2, 1, mp.pi])/mp.pi


def force(r):
    # mpmath takes the parameter, i.e. the square of the modulus.
    return 2*mp.ellipe(1/r**2)/(mp.pi*(r**2-1))


def check(L, multiplier):
    r = mp.findroot(lambda v: force(v)-multiplier*v, (1+1.9/L, 1+2.3/L))

    def distance(t):
        return mp.sqrt(1+r*r-2*r*mp.cos(t))

    grad = average(lambda t: (r-mp.cos(t))/distance(t)**3)
    curv = average(lambda t: (3*(r-mp.cos(t))**2-distance(t)**2)/distance(t)**5)
    for direct, formula in [
        (grad, force(r)),
        (curv, -mp.diff(force, r)),
        (average(lambda t: distance(t)**-2), 1/(r*r-1)),
        (average(lambda t: distance(t)**-4), (r*r+1)/(r*r-1)**3),
    ]:
        if not abs(direct-formula) < abs(direct)*mp.mpf('1e-35'):
            raise ArithmeticError("circular identity failed")
    if not (1.899 < (r-1)*L < 2.24 and (multiplier+curv)/L**2 > .049):
        raise ArithmeticError("well bounds failed")


for endpoint in (76, 85, 94, 110):
    for shift in ('-0.02', '0.08'):
        check(endpoint, endpoint/(2*mp.pi)+mp.mpf(shift))
print("Circular averages match quadrature at 8 test points (numerical only)")
