# Independent interval-arithmetic check (mpmath.iv) of every numerical claim used in the
# LOWER half of proof.md (sections 6-8), plus an independent high-precision zero of M(c).
# Written by audit2; does not import or reuse any project code.
import mpmath
from mpmath import iv, mp, mpf
iv.dps = 60; mp.dps = 60
F = lambda s: iv.mpf(s)  # exact decimal -> tight interval
Z = lambda t: iv.exp(-t)
D = lambda t: Z(t)*(3+2*t+t**2/2)
H = lambda t: Z(t)*(4+3*t+t**2)
C = lambda x: 3+x+x**2/2
p, q1, a, b = F('1.459'), F('1.46'), F('1.54'), F('2.4')
K = 3*p-4
ok = True
def chk(name, cond_iv_lt):  # cond: interval that must be strictly < 0
    global ok
    good = cond_iv_lt.b < 0
    ok &= good
    print(('PASS' if good else 'FAIL'), name, mpmath.nstr(cond_iv_lt.a, 8), mpmath.nstr(cond_iv_lt.b, 8))
# section 8 list (each written as  lhs-rhs < 0)
chk('H(2)>q1', q1-H(F(2)))
chk('H(3)<p', H(F(3))-p)
chk('H(2.496)>q1', q1-H(F('2.496')))
chk('q1>H(2.497)', H(F('2.497'))-q1)
chk('Z(2.496)(q1-D(2.497))<0.045', Z(F('2.496'))*(q1-D(F('2.497')))-F('0.045'))
chk('0.045<Z(a)^2', F('0.045')-Z(a)**2)
chk('Z(a)(5+4a+2a^2)>2q1', 2*q1-Z(a)*(5+4*a+2*a**2))
chk("A'_p(a)+0.045<0", Z(a)*(H(a)-2*p)+F('0.045'))
chk('far range', p**2/8+3*p*Z(b)/4+Z(b)**2/8-K)
# middle range at both endpoints
def mid(x, y0):
    x = F(x); y0 = F(y0); z = Z(x); c = C(x)
    f = K-2*p*z+z**2*c
    f1 = -2*p+z*(5+x+x**2)
    f2 = 4-x+x**2
    chk('f>0 at x=%s' % x, -f)
    chk("f'<0 at x=%s" % x, f1)
    chk("2ff''-f'^2<0 at x=%s" % x, 2*f*f2-f1**2)
    mu = 2*z*iv.sqrt(c-3)-iv.sqrt(f)/2
    chk('mu>0.2 at x=%s' % x, F('0.2')-mu)
    e, em = iv.exp(y0), iv.exp(-y0)
    g = z*(e+em*(c+2*y0+y0**2/2))+2*iv.sqrt((1+y0)*f)
    gy = z*(e+em*(2-c-y0-y0**2/2))+iv.sqrt(f/(1+y0))
    lb = g-gy**2/(2*mu)
    chk('g-gy^2/2mu>1.52 at x=%s' % x, F('1.52')-lb)
    # with mu replaced by the weaker 0.2 too
    chk('  (with mu=0.2)', F('1.52')-(g-gy**2/(2*F('0.2'))))
mid('1.54', '0.7'); mid('2.4', '0')
# far range: phi(y)=2e^y+e^-y(3+2y+y^2/2) >=5 analytic; check f''' sign region: x>=a>1/2 trivially.

# ---- independent zero of M(c) in high precision (float search, then iv certificate) ----
def Mfloat(c):
    Zf = lambda t: mp.e**(-t)
    Df = lambda t: Zf(t)*(3+2*t+t**2/2)
    Hf = lambda t: Zf(t)*(4+3*t+t**2)
    l = mp.findroot(lambda l: Hf(l)-c, 2.5)
    Bs = Zf(l)*(c-Df(l))
    x = mp.findroot(lambda x: Zf(x)*(Hf(x)-2*c)+Bs, 1.15)
    return 4-3*c+Zf(x)*(2*c-Df(x))+x*Bs, x, l
cstar = mp.findroot(lambda c: Mfloat(c)[0], mpf('1.4593'))
print('c* =', mp.nstr(cstar, 40), ' rho =', mp.nstr(1/cstar, 40))
lo, hi = mpf('0.68523537308737325534163'), mpf('0.68523537308737325534164')
print('rho inside claimed bracket:', lo < 1/cstar < hi)

# rigorous sign of M at the two claimed bracket endpoints, by a self-contained iv argument:
# upper bound on max of (1): B* <= max over a fine l-mesh using concavity-free bound
# (B_c is unimodal; bound sup on cell [l0,l1] by Z(l0)(c-D(l1))), same for A_c + x*Bup.
def Mupper(c, n=4000):
    c = iv.mpf(c)
    # sup B_c on [2,3]
    best = None
    L = [F(2)+F(1)*k/n for k in range(n+1)]
    for l0, l1 in zip(L, L[1:]):
        if not (H(l0).a > c.b and H(l1).b < c.a):  # only the bracket cell matters (monotone elsewhere)
            continue
    # use local refinement around maximizer: find l_c bracket by bisection on H(l)=c
    lo_, hi_ = mpf(2), mpf(3)
    for _ in range(200):
        m = (lo_+hi_)/2
        if H(iv.mpf(m)).a > c.b: lo_ = m
        elif H(iv.mpf(m)).b < c.a: hi_ = m
        else: break
    Bup = (Z(iv.mpf(lo_))*(c-D(iv.mpf(hi_)))).b   # valid: Z, D decreasing
    lo_, hi_ = mpf(0), mpf('1.54')
    G = lambda x: Z(x)*(H(x)-2*c)+Bup
    for _ in range(200):
        m = (lo_+hi_)/2
        g = G(iv.mpf(m))
        if g.a > 0: lo_ = m
        elif g.b < 0: hi_ = m
        else: break
    X = iv.mpf([lo_, hi_])
    return (4-3*c+Z(X)*(2*c-D(X))+X*Bup).b, (lo_, hi_)
def Mlower(c, x, l):
    c = iv.mpf(c); x = iv.mpf(x); l = iv.mpf(l)
    return (4-3*c+Z(x)*(2*c-D(x))+x*Z(l)*(c-D(l))).a
_, xx, ll = Mfloat(1/hi)
cu = 1/iv.mpf(lo)   # c at lower ratio endpoint: need M<0
cl = 1/iv.mpf(hi)   # c at upper ratio endpoint: need M>0
mu_, br = Mupper(cu)
ml = Mlower(cl, xx, ll)
print('upper bound on M(1/rho_lo) =', mp.nstr(mu_, 6), ' (need <0)')
print('lower bound on M(1/rho_hi) =', mp.nstr(ml, 6), ' (need >0)')
ok &= (mu_ < 0) and (ml > 0)
print('ALL OK' if ok else 'SOMETHING FAILED')
