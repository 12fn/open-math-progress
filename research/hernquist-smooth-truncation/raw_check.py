"""Independent floating-point check only. No imports from certificate.py."""
from math import pi, sqrt, erfc, log, fsum


def check(R, d, alpha, n, z=0.95):
    # alpha = lambda * R**2. For the sharp control use a fixed probe depth.
    width = R*d
    depth = z*(width if d else 0.01*R)
    dr = depth/n

    def rho(r):
        s = 1.0
        if r >= R:
            return 0.0
        if width and r > R-width:
            s = erfc(log((r-(R-width))/(R-r))/sqrt(2))/2
        return s/(2*pi*r*(1+r)**3)

    # Thin spherical shells at midpoint radii. Keep the inner core and
    # the gap up to the last probe point on their own meshes.
    def mass(a, b, count):
        if a == b:
            return 0.0
        h = (b-a)/count
        return 4*pi*h*fsum(r*r*rho(r) for r in
                           (a+(j+0.5)*h for j in range(count)))

    r = [R-i*dr for i in range(n+1)]
    cut = min(R-width, r[n])
    inner = mass(0, cut, 8*n) + mass(cut, r[n], n)
    shell = [mass(r[i+1], r[i], 1) for i in range(n)]
    m = [inner]*(n+1)
    for i in reversed(range(n)):
        m[i] = m[i+1]+shell[i]
    psi = []
    exterior = 0.0
    for i in range(n+1):
        psi.append(m[i]/r[i]+exterior)
        if i < n:
            exterior += shell[i]/(r[i]-dr/2)

    # Fit constants f_j on each energy bin to the raw density at each
    # mesh point. Each weight is a difference of velocity ellipsoid
    # volumes. No density derivatives or inverse quadrature.
    f = []
    for i in range(1, n+1):
        factor = 4*pi/3/(1+alpha*(r[i]/R)**2)
        v = [(2*(psi[i]-p))**1.5 for p in psi[:i+1]]
        known = fsum((v[j]-v[j+1])*fj for j, fj in enumerate(f))
        f.append((rho(r[i])/factor-known)/v[i-1])
    return psi[0], psi[-1], f[-1]


if __name__ == "__main__":
    print("Floating point only. Last energy bin, successive refinements.")
    print("   R       d  lambda*R^2    Psi(R)    Psi(probe)     f_100         f_400         f_800")
    for R, d, a in [(4,.01,-1), (4,.001,-1), (2,.05,-1), (8,.05,-1),
                    (.1,.05,-1), (100,.05,-1), (4,.05,0), (4,.05,1),
                    (4,.4,-1), (4,0,-1)]:
        ans = [check(R,d,a,n) for n in (100,400,800)]
        print(f"{R:5g}  {d:6g} {a:8g}    {ans[-1][0]:.8f} {ans[-1][1]:.8f}",
              *(f"{row[2]: .6e}" for row in ans))
