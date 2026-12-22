"""Second AI check of additions.md, section 1, floating point only. Stars with both centres held fixed (zero offsets).
Everything is measured from Cartesian coordinates. Needs numpy, scipy and mpmath."""
import numpy as np
from mpmath import mp, mpf, sqrt, sin, cos, pi, acos, findroot
from scipy.optimize import minimize
mp.dps = 50
np.seterr(invalid="ignore")    # the search may try impossible shapes, which count as no value


def star(n, v):
    s, b = sin(pi*v/n), sin(pi*(n//2)/n)**2
    d = 1-s*s
    return s, d, b, sqrt(d*(sqrt(1+b*(b/(s*s)-1))-1)/b)


def place(n, v, height, X, Y):
    """Put ring points at heights height+X_i and Y_i on unit spheres round the centres.
    Walk round the circuit keeping each strut and crossing cable at its length. Return points and
    the length error of the last strut, the only one not enforced."""
    s, d, b, _ = star(n, v)
    ls, lc = 2+2*s+height**2, 2-2*s+height**2
    P = [None]*(2*n)
    ang = mpf(0)
    i = 0
    up = lambda i, a: (sqrt(1-X[i]**2)*cos(a), sqrt(1-X[i]**2)*sin(a), height+X[i])
    lo = lambda j, a: (sqrt(1-Y[j]**2)*cos(a), sqrt(1-Y[j]**2)*sin(a), Y[j])
    P[0] = up(0, ang)

    def plan(i, j, L):
        r, q, z = sqrt(1-X[i]**2), sqrt(1-Y[j]**2), height+X[i]-Y[j]
        return -acos((r*r+q*q+z*z-L)/(2*r*q))    # lower minus upper plan angle
    for _ in range(n):
        j = (i+v) % n
        ang += plan(i, j, lc)
        P[n+j] = lo(j, ang)
        ang -= plan(j, j, ls)
        i = j
        if i:
            P[i] = up(i, ang)
    end = up(0, ang)
    base = 2*pi*v    # one circuit turns v times
    return P, end, ang-base


def wave(n, v, h):
    s, d, b, _ = star(n, v)
    x = s*h*h/d
    M = sqrt(b+(1-b)*x*x)
    m = next(k for k in range(1, n) if (k*v-n//2) % n == 0)
    if n % 2 == 0:
        U = [mpf((-1)**i) for i in range(n)]
        return U, [-u for u in U]
    th = 2*pi*(m*v % n)/n
    dl = mp.arg(((1+x)*mp.expj(-th)-(1-x))/(2*M))
    return [sqrt(2)*cos(2*pi*m*i/n+1) for i in range(n)], [sqrt(2)*cos(2*pi*m*i/n+1+dl) for i in range(n)]


def dist(p, q):
    return sqrt(sum((a-b)**2 for a, b in zip(p, q)))


def flex(n, v, ratio, t):
    h = star(n, v)[3]*ratio
    U, W = wave(n, v, h)
    zero = [mpf(0)]*n
    P0 = place(n, v, h, zero, zero)[0]
    if ratio == 1:      # second-order shift found by the search, sizes from the ascent below
        F = lambda k: place(n, v, h, [t*u+k*best[0] for u in U], [t*w+k*best[1] for w in W])[2]
        best = ascent(n, v, t)
    else:               # shrink the lower wave until the circuit closes
        F = lambda k: place(n, v, h, [t*u for u in U], [t*k*w for w in W])[2]
    f0 = F(mpf(0 if ratio == 1 else 1))
    lo, hi = (mpf(0), mpf(1)) if ratio == 1 else (mpf(1), mpf(0))
    assert F(lo)*F(hi) < 0, (n, v, ratio)
    k = findroot(F, (lo, hi), solver='anderson', tol=1e-90, maxsteps=300)
    if ratio == 1:
        X, Y = [t*u+k*best[0] for u in U], [t*w+k*best[1] for w in W]
    else:
        X, Y = [t*u for u in U], [t*k*w for w in W]
    P, end, _ = place(n, v, h, X, Y)
    A, B = (0, 0, h), (0, 0, mpf(0))
    err = max([abs(dist(P[i], A)-1) for i in range(n)]+[abs(dist(P[n+i], B)-1) for i in range(n)]
              + [abs(dist(P[i], P[n+i])-dist(P0[i], P0[n+i])) for i in range(n)]
              + [abs(dist(P[i], P[n+(i+v) % n])-dist(P0[i], P0[n+(i+v) % n])) for i in range(n)])
    change = max(abs(dist(P[i], B)-dist(P0[i], B)) for i in range(n))
    print('(%d,%d) H/H*=%s size %s: length error %s, a non-member distance changes by %s'
          % (n, v, mp.nstr(ratio, 3), mp.nstr(t, 2), mp.nstr(err, 2), mp.nstr(change, 3)))


def ascent(n, v, t):
    """Constant shifts of size of order t^2 that make the closure positive, or None."""
    h = star(n, v)[3]
    U, W = wave(n, v, h)
    def f(y):
        e = place(n, v, h, [t*u+t*t*mpf(float(y[0])) for u in U], [t*w+t*t*mpf(float(y[1])) for w in W])[2]
        return float(e/t**4*sqrt(star(n, v)[1])/n) if mp.im(e) == 0 else 1e9
    r = minimize(f, [0., 0.], method='Nelder-Mead', options=dict(initial_simplex=[[0, 0], [.5, 0], [0, .5]]))
    return [t*t*mpf(float(z)) for z in r.x]


def closure_np(n, v):
    s, d, b, h = map(float, star(n, v))
    ls, lc = 2+2*s+h*h, 2-2*s+h*h
    j = (np.arange(n)+v) % n

    def E(z):
        X, Y = z[:n], z[n:]
        r, q = np.sqrt(1-X*X), np.sqrt(1-Y*Y)
        a = -np.arccos((r*r+q*q+(h+X-Y)**2-ls)/(2*r*q))
        e = -np.arccos((r*r+q[j]**2+(h+X-Y[j])**2-lc)/(2*r*q[j]))
        return (np.sum(a-np.arccos(s))-np.sum(e+np.arccos(s))+n*np.pi)*np.sqrt(d)/n
    return E


def largest(n, v, r, starts=40):
    """Largest closure on the sphere where the mean square of the upper heights plus lower is 2 r^2."""
    E = closure_np(n, v)
    rng = np.random.default_rng(0)
    nrm = lambda z: z/np.linalg.norm(z)*r*np.sqrt(2*n)
    g = lambda z: -E(nrm(z))/r**4
    top = -1e99
    for _ in range(starts):
        o = minimize(g, rng.normal(size=2*n), method='BFGS', options=dict(gtol=1e-9, maxiter=2000))
        o = minimize(g, nrm(o.x)/r, method='BFGS', options=dict(gtol=1e-10, maxiter=2000))
        top = max(top, -o.fun)
    return top


if __name__ == '__main__':
    for n, v in [(4, 1), (6, 1), (7, 2), (9, 2)]:
        flex(n, v, mpf('.5'), mpf('.01'))
        flex(n, v, mpf('.99'), mpf('.01'))
    flex(6, 1, mpf(1), mpf('.01'))
    flex(8, 1, mpf(1), mpf('.01'))
    print('largest closure / size^4 over all small height changes at H_* (negative: only the start closes)')
    for n, v in [(4, 1), (8, 3), (7, 2), (11, 3), (6, 1), (5, 1)]:
        print('(%d,%d)' % (n, v), ' '.join('%.5g' % largest(n, v, r) for r in (.1, .05)))
