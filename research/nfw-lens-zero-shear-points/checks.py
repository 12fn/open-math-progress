"""Floating-point stress tests only. Standard library, Python 3.9+."""
import cmath
from decimal import Decimal, localcontext
from math import acosh, acos, atan, cos, exp, fsum, hypot, log, pi, sqrt

# kappa_s = 1. HK (16) and (21), with the series around a=1.
def profile(a):
    u = 1-a*a
    if abs(u) < .01:
        return (sum(u**j/(2*j+1) for j in range(10)),
                2*sum(u**j/(2*j+3) for j in range(10)))
    F = acosh(1/a)/sqrt(u) if a < 1 else acos(1/a)/sqrt(-u)
    return F, 2*(F-1)/u


def nodes(n=16):
    # Legendre quadrature, no nodes at singular endpoints.
    for i in range(n):
        z = cos(pi*(i+.75)/(n+.5))
        for _ in range(6):
            a, b = 0., 1.
            for k in range(1, n+1):
                a, b = b, ((2*k-1)*z*b-(k-1)*a)/k
            slope = n*(a-z*b)/(1-z*z)
            z -= b/slope
        yield z, 2/((1-z*z)*slope**2)


GL = list(nodes())


def panels(cuts):
    for lo, hi in zip(cuts, cuts[1:]):
        for z, w in GL:
            yield (hi+lo+(hi-lo)*z)/2, w*(hi-lo)/2


# Independent route. Direct complex integral (13)/(24), including the
# varying upper limit. No real Hessian kernel, no trace identity, no (46).
# Fine interior panels resolve the near branch point for flat off-axis lenses.
raw_nodes = list(panels([j/32 for j in range(32)] + [.984375, .99609375,
                         1-2**-10, 1-2**-12, 1-2**-14, 1-2**-16, 1]))


def raw(x, y, e):
    z = complex(x, y)
    q = sqrt(1-e*e)
    a = hypot(x, y/q)
    total = 0j
    for s, weight in raw_nodes:
        r = a*s*s
        total += weight*2*a*s*r*profile(r)[1]/cmath.sqrt(1-(e*r/z)**2)
    return (2*q*total/z).conjugate()


def finite(x, y, e):
    def diff(dx, dy):
        h = .0003*hypot(x, y)*sqrt(1-e*e)
        def f(i):
            return raw(x+i*h*dx, y+i*h*dy, e)
        return (8*(f(1)-f(-1))-(f(2)-f(-2)))/(12*h)
    return diff(1, 0), diff(0, 1)


def shear(dx, dy):
    return complex((dx.real-dy.imag)/2, (dx.imag+dy.real)/2)


# Separate evaluations of the candidate kernels and paper formulas.
def real_hessian(x, y, e):
    q = sqrt(1-e*e)
    h11 = h22 = h12 = 0.
    for s, w in raw_nodes:
        u = s**4
        D = 1-e*e*u
        r = sqrt(u)*hypot(x, y/sqrt(D))
        F, K = profile(r)
        v = 1-r*r
        # r K'(r) from r F' = k - F, with removable singularity.
        rKp = ((K-2*F+2*r*r*K)/v if abs(v) > .01 else
               -4*r*r*sum((j+1)*v**j/(2*j+5) for j in range(9)))
        b = u*rKp/(r*r)
        m = q*w*4*s**3/sqrt(D)
        h11 += m*(K+x*x*b)
        h12 += m*x*y*b/D
        h22 += m*(K+y*y*b/D)/D
    return complex(h11,h12), complex(h12,h22)


def printed(x, y, e):
    # Direct transcription of HK (35)-(37) with removable f0 at a=1.
    d = e*e
    q = sqrt(1-d)
    X, Y = x*x, y*y
    F, K = profile(hypot(x, y/q))
    f0 = 1-q/2+(1-d*X)*K/(4*q)
    f1 = F/q
    f2 = log(hypot(x,y)/(1+q))
    f3 = atan(x*y*(1-q)/(q*X+Y))
    p, m = X-Y-d, X+Y
    delta = ((x-e)**2+Y)*((x+e)**2+Y)
    E, L = p*(m*m-d*d)-8*d*X*Y, (m+d)**2-4*d*(Y+d)
    g1 = (delta*p*f0 + (2*d*(X-1)*(p*p-4*X*Y)
          -p**3*(3+d)/2+6*X*Y*(d-1)*p)*f1 - E*f2 + 2*x*y*L*f3)
    g2 = (2*x*y*delta*f0 + x*y*((m+d)*((5*d-3)*X-3*(1+d)*Y
          +(5-3*d)*d)-4*d*X*(1+d))*f1 - 2*x*y*L*f2 - E*f3)
    return 4*q*complex(g1,g2)/delta**2


def circular_small(x, y):
    # (35)-(37) with d=0, collecting the common x^2-y^2 and 2xy.
    # Use extra digits because F and log(a/2) nearly cancel.
    with localcontext() as ctx:
        ctx.prec = 50
        x, y = Decimal(x), Decimal(y)
        m = x*x+y*y
        b = (1-m).sqrt()
        F = ((1+b)/m.sqrt()).ln()/b
        f0 = (1+(F-1)/(1-m))/2
        c = 4*(f0-3*F/2-(m.sqrt()/2).ln())/(m*m)
        return complex((x*x-y*y)*c,2*x*y*c)


def axis(a, e, minor):
    q = sqrt(1-e*e)
    def term(t):
        if minor:
            w = 2*q*q*t/(q*q+(e*t)**2)**1.5
        else:
            w = 2*q*t/(1-(e*t)**2)**1.5
        return w*profile(a*t)[1]
    return fsum(w*2*s*term(s*s) for s,w in raw_nodes)-profile(a)[1]


def audit():
    errors = dict(H=0., trace=0., symmetry=0., printed=0., axes=0.)
    count = 0
    for e in [0., .15, .6, .9, .973, .999]:
        q = sqrt(1-e*e)
        pts = [(x,y*q) for x in (-.34,.34) for y in (-.7,.7)]
        pts += [(3.,4.), (-.6,.8*q), (1e-6,-2e-6), (0.,-q),
                (0.,.01*q), (0.,3*q), (1.,0.), (-.13,0.), (5.,0.)]
        if e:
            pts += [(e,0.),(-e,0.)]
        for x,y in pts:
            count += 1
            dx,dy = finite(x,y,e)
            a = hypot(x,y/q)
            K = profile(a)[1]
            h,k = real_hessian(x,y,e)
            g = shear(dx,dy)
            if x*y:
                assert g.imag*x*y < 0
            if y == 0:
                assert g.real < 0
            errors['H'] = max(errors['H'],abs(dx-h),abs(dy-k))
            errors['trace'] = max(errors['trace'],abs(dx.real+dy.imag-2*K))
            errors['symmetry'] = max(errors['symmetry'],abs(dx.imag-dy.real))
            if not (y == 0 and abs(x) == e):
                formula = printed(x,y,e)
                if e == 0 and a < .001:
                    print('Small circular case, uncorrected binary64 discrepancy',
                          '%.3g' % abs(g-formula))
                    formula = circular_small(x,y)
                errors['printed'] = max(errors['printed'],abs(g-formula))
            if x*y == 0:
                ga = axis(a,e,True) if x == 0 else -axis(a,e,False)
                errors['axes'] = max(errors['axes'],abs(g-ga))
    print(count, 'positions. Maximum absolute discrepancies')
    for key,value in errors.items():
        print(key, '%.3g' % value)
    assert max(errors.values()) < 1e-5


def scan():
    print('e        positive y        raw gamma1        HK gamma1')
    for e in [.15,.3,.6,.9,.973,.999,.9999]:
        q = sqrt(1-e*e)
        low, high = -120., 12.
        assert axis(exp(low),e,True)<0<axis(exp(high),e,True)
        # Look independently for extra sign changes in a broad log grid.
        signs = [shear(*finite(0.,q*exp(i),e)).real > 0 for i in range(-120,13,2)]
        assert sum(u != v for u,v in zip(signs,signs[1:])) == 1
        for _ in range(55):
            mid = (low+high)/2
            if axis(exp(mid),e,True)>0:
                high = mid
            else:
                low = mid
        y = q*exp(mid)
        def direct(t):
            return shear(*finite(0.,t,e)).real
        g = direct(y)
        p = printed(0.,y,e).real
        print('%-7g  %-16.10g  % .3e        % .3e' % (e,y,g,p))
        assert direct(.95*y) < 0 < direct(1.05*y)
        assert max(abs(g),abs(p)) < 1e-5


if __name__ == '__main__':
    audit()
    scan()

