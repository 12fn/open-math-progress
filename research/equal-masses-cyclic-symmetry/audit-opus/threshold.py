"""Scalar check for the original threshold estimates (see ../threshold.md) (interval arithmetic, mpmath.iv). Usage: threshold.py [L0 e [kmax]]
Checks all inequalities for every N>=exp(L0) and N>=(6k)^e, or for every N>=exp(L0) and 2<=k<=kmax."""
import sys
from mpmath import iv, mpf
iv.dps=40
I=lambda x: iv.mpf(str(x)) if isinstance(x,float) else iv.mpf(x)
one0=iv.mpf(1); pi=iv.pi; up=lambda x: iv.mpf(x.b); lo=lambda x: iv.mpf(x.a)
def check(L0,e0,kmax=None,gam='0.26',kap='0.36',verbose=True):
    q=one0/I(e0) if not kmax else iv.mpf(0)
    L=I(L0); gam,kap=iv.mpf(gam),iv.mpf(kap); one=I(1)
    ok=[]
    def req(name,a,b):
        ok.append(a.b<b.a)
        if verbose: print('%-34s %s < %s %s'%(name,iv.nstr(up(a),6),iv.nstr(lo(b),6),'' if ok[-1] else '  FAIL'))
    # monomial sup: C k^a L^b N^e over N>=e^L0 and the k range, value returned at BOTH k-endpoints
    def term(C,a,b,e):
        out=[]
        a,b,e=map(iv.mpf,(a,b,e))
        ends=[(one*2,0)]+([(I(kmax),0)] if kmax else [(one/6,q)])
        for k0,qq in ends:
            ee=e+a*iv.mpf(qq)              # total N exponent on this endpoint
            assert ee.b<0 or (ee.b<=0 and b.b<=0)
            assert b.b<=(-ee*L).a          # L^b e^{ee L} is nonincreasing for L>=L0
            out.append(C*iv.exp(a*iv.log(k0)+b*iv.log(L)+ee*L))
        return out
    add=lambda *ts:[sum(x,I(0)) for x in zip(*ts)]
    mx=lambda t: iv.mpf(max(x.b for x in t))
    # A. Lambda=lambda/N, La- L <= Lambda <= La+ L
    lam_lo=1/(2*pi)-iv.mpf('0.02')/L; lam_hi=1/(2*pi)+iv.mpf('0.08')/L
    # B. root radius
    g1=1/(2*lam_lo*L)                       # from E<=pi/2
    k2=1-1/(1+g1)**2                        # k'^2 at the largest r
    kp=iv.sqrt(k2)
    E=1+k2/2*(iv.log(4/kp)-iv.mpf('0.5'))+k2*k2*iv.log(4/kp)  # upper bound, see text
    gp=E/(pi*lam_lo)                        # g<=gp/L
    G0=gp/L
    gm=1/(pi*lam_hi)/(1+iv.mpf('1.5')*G0+G0**2/2)*iv.mpf('0.9999') # g-3h>=gm/L
    d=2*gm                                  # r^2-1>=d/L
    r2p=(1+G0*iv.mpf('1.0001'))**2+1
    a2=1/d; a4=r2p/d**3; a3=iv.sqrt(a2*a4)  # averages: a2 L, a3 L^2, a4 L^3
    s=iv.mpf('1.01')
    # C. T>=tau N L^2
    r=1+G0; ratio=pi/4*r*iv.sqrt(G0*(2+G0))
    tau=(4/pi)*(1-ratio)/(gp*(2+G0))**2
    # D. sup norm: S_U
    fac=iv.mpf(4)/pi**2; den=L+iv.mpf('0.51')
    x=1/(lam_lo*L); base=5-x
    SU=I(0)
    for l in range(2,101):
        v=1+fac*l*l*(L-iv.log(2*l))/den
        SU+=1/iv.mpf(max(v.a,base.a))
    SU+=(1/(fac*L/4/den))/100+iv.mpf('0.001')
    SU=1+2*SU
    u=iv.sqrt(SU/lam_lo)                    # |v|<=u/(N sqrt L)
    c=(1-x)/(5-x)
    # constants of B and delta : B=beta P sqrt L, 1/delta=eta P^2 L
    beta=a2*s*u/(gam*c)*iv.mpf('1.01'); 
    H=iv.mpf('0.375')*((iv.mpf(q) if not kmax else iv.log(6*I(kmax))/L)+1/L)
    need=gam**2*c*beta**2/(1-kap)+H+4*pi*a2/12
    eta=need*(1+G0)*iv.mpf('1.02')
    if verbose: print('g in [%s,%s]/L  tau=%s  u=%s  c=%s beta=%s eta=%s'%tuple(iv.nstr(y,5) for y in (lo(gm),up(gp),lo(tau),up(u),lo(c),up(beta),up(eta))))
    # upper bounds h=t3 N^-1/3 L^-2/3, sigma=t2 N^-1/2 L^-1
    t3=iv.exp(-iv.log(tau)/3); t2=1/iv.sqrt(tau); six=I(6); r2=iv.sqrt(I(2))
    th=iv.mpf(1)/3; hf=iv.mpf('0.5')
    req('lemma 1',gam+2*kap,one); req('lemma 2',gam+gam**2/(2*(1-kap)),(1-kap)/2)
    # smallness
    e2=term(2*beta*6*iv.sqrt(t3),hf,hf-th,-th/2)            # 2 B sqrt(h)/sqrt k
    req('chain displacement/h',mx(e2),iv.mpf('0.01'))
    req('core displacement*L',mx(term(r2*beta*6*u,1,1,-1)),iv.mpf('0.00001'))
    req('3 h L',mx(term(3*t3,0,th,-th)),iv.mpf('0.00001'))
    req('core chords',mx(term(4*r2*beta*6,1,hf,-hf)),iv.mpf('0.001'))
    req('angle spread/delta',mx(term(2*beta*6*t2*eta*36,iv.mpf('2.5'),hf,-hf)),iv.mpf('0.01'))
    req('h/delta',mx(term(iv.mpf('2.2')*t3*eta*36,2,th,-th)),iv.mpf('0.01'))
    req('quadrature/sum',mx(term(12*pi/gm,0,1,-1)),iv.mpf('0.001'))
    # gradients divided by c B
    cb=c*beta*6
    G=add(term(iv.mpf('0.5')*6*a4*iv.sqrt(iv.mpf('3.01'))*iv.exp(-iv.log(tau)*7/6)/cb,-hf,iv.mpf(1)/6,-iv.mpf(1)/6),
          term(4*pi*a3*t2*iv.sqrt(six)/cb,-hf,hf,-hf),
          term(iv.mpf('24.5')*eta**2*I(6)**4*iv.sqrt(six)*t2/cb,iv.mpf('3.5'),hf,-hf))
    req('gradient/(cB)',mx(G)+a2*s*u/(beta*c),gam)
    p2=pi/2; z3=iv.mpf('1.2021')
    J=add(term(iv.mpf(48)*iv.mpf('1.01')*r2*beta*6,1,hf,-hf),          # inner energy
          term(iv.mpf('6.6')*a4/tau*t3+3*t3,0,th,-th),                 # well
          term(4*beta*6*t2,1,-hf,-hf),                                 # frame rotation
          term(6*iv.mpf('2.23')*iv.mpf('1.04')*2*beta*6*iv.sqrt(t3),hf,hf-th,-th/2), # chains
          term(12*pi*a4*t2**2,0,1,-1),                                 # quadrature
          term(2*s*a3*u*u*6,1,1,-1),                                   # deformation, core-core
          term(4*s*a3*u*t2*iv.sqrt(six),hf,hf,-hf),                    # deformation, mixed
          term(6*s*a4*r2*beta*6*u*t2**2,1,1,-1),                       # deformation, satellites
          term(24*p2**3*z3*iv.mpf('1.05')*eta**3*I(6)**6*t2**2,6,1,-1))   # clusters
    req('Hessian error/c',mx(J)/c,kap)
    return all(ok)
if __name__=='__main__':
    a=list(map(int,sys.argv[1:]))
    if a:
        r=check(*a); print('ALL OK' if r else 'FAILED'); sys.exit(not r)
    for args in ((94,11),(110,10),(76,0,2),(85,0,40)):
        print('L0, exponent, kmax =',args); assert check(*args); print('ALL OK\n')
