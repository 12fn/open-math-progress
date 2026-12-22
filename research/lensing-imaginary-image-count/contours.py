"""Floating point experiment, not part of the proof. Run with python3 -I contours.py."""
import os
for key in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS","BLIS_NUM_THREADS"):
    os.environ[key]="1"
import cmath
from numpy.polynomial import Polynomial as P

Z=P([0.,1.])
A=1+Z**2
B=4+Z**2
cases={
    # numerator, denominator, known common factor to discard in clearing phi'
    "rational": (P([1]), A, P([1])),
    "simG": (P([1]), 1+Z**2/2+Z**4/8, P([1])),
    "stack": (P([4]), A*B, P([1])),
    "equal": (B+2*A, A*B, P([1])),
    "wider": (B+4*A, A*B, P([1])),
    "vertical": (-2*Z, A, P([1])),
    "double": (A-Z, A**2, A),
    "square": (P([1]), A**2, A),
    "mixed": (P([4]), A**2*B, A),
    "triple": (P([1]), A**3, A**2),
}

def trial(name,k,beta,verbose=False,traces=None):
    n,d,remove=cases[name]
    # Phase with real constant deleted. Direct derivatives in the z plane.
    num=(Z-beta)*d*d-k*(n.deriv()*d-n*d.deriv())
    poly,rem=divmod(num,remove)
    assert not any(rem.coef)
    def horner(p):
        a=list(map(float,p.coef[::-1]))
        def at(z):
            y=0
            for b in a:
                y=y*z+b
            return y
        return at
    N,D,N1,D1,N2,D2=map(horner,(n,d,n.deriv(),d.deriv(),n.deriv(2),d.deriv(2)))
    def phase(z):
        return z*(z/2-beta)-k*N(z)/D(z)
    def grad(z):
        q=D(z)
        return z-beta-k*(N1(z)-N(z)*D1(z)/q)/q
    def second(z):
        q=D(z)
        return 1-k*(N2(z)-N(z)*D2(z)/q-2*D1(z)*(N1(z)-N(z)*D1(z)/q)/q)/q
    critical=[]
    for root in poly.roots():
        z=complex(root)
        for _ in range(5):
            z-=grad(z)/second(z)
        assert abs(grad(z))/beta<2e-9
        assert all(abs(z-v)>1e-6 for v in critical)
        critical.append(z)
    assert sum(abs(z.imag)<1e-9 for z in critical)==1
    poles=list(map(complex,d.roots()))
    obstacles=poles+critical
    def tangent(z):
        u=grad(z)
        return -1j*u.conjugate()/abs(u)
    def rk(z,t):
        a=tangent(z)
        b=tangent(z+a*t/2)
        c=tangent(z+b*t/2)
        e=tangent(z+c*t)
        return z+t*(a+2*b+2*c+e)/6
    def follow(s,sign,step):
        start=phase(s)
        v=cmath.sqrt(-1j/second(s))
        z=s+sign*step**3*min(abs(s-p) for p in poles)*v/abs(v)
        trace=[s,z]
        err=0.
        for _ in range(12000):
            t=step*min(1.,min(abs(z-q) for q in obstacles))
            y=rk(z,t)
            err=max(err,abs(phase(y).real-start.real)/beta)
            if phase(y).imag<=0: # h=-Im(phi) is increasing
                lo,hi=0.,t
                for _ in range(42):
                    mid=(lo+hi)/2
                    if phase(rk(z,mid)).imag>0:
                        lo=mid
                    else:
                        hi=mid
                end=rk(z,(lo+hi)/2)
                assert abs(phase(end).imag)/beta<2e-9
                if traces is not None and step==0.02:
                    traces.append((-start/beta,trace+[end]))
                return end,err
            assert phase(y).imag <= phase(z).imag+1e-12*beta
            trace.append(y)
            z=y
        raise ArithmeticError("stalled")
    low=sorted((z for z in critical if z.imag < -1e-9),key=lambda s:phase(s).real)
    assert all(phase(z).imag*z.imag<0 for z in critical if abs(z.imag)>1e-9)
    hits=[]
    totalerr=diff=0.
    for s in low:
        ends=[]
        for sign in (-1,1):
            a,_=follow(s,sign,0.04)
            b,err=follow(s,sign,0.02)
            diff=max(diff,abs(a-b))
            totalerr=max(totalerr,err)
            ends.append(b)
        real=[e.real for e in ends if abs(e.imag)<1e-8]
        assert len(real)<=1 and all(abs(e.imag)<1e-8 or abs(e.imag)>.3 for e in ends)
        hits.extend(real)
        if verbose:
            print(f"   s={s:+.7f}  h=0 endpoints {ends[0]:+.7f}  {ends[1]:+.7f}")
    assert totalerr<1e-6 and diff<2e-5
    print(f"{name:9} {k:+3} {beta:5}   {len(hits)}/{len(low)}   {totalerr:.1e}   {diff:.1e}  "+
          " ".join(f"{x:+.7f}" for x in sorted(hits)))
    return len(hits)

if __name__=="__main__":
    print("profile     k  beta  hit/low  H drift/b  end diff  real crossings")
    for name in cases:
        for k in ((-1,1) if name in ('rational','simG','stack') else (1,)):
            for beta in (100,1000):
                trial(name,k,beta,beta==100 and k==1)
    for beta in (1,3):
        trial('rational',-1,beta)
