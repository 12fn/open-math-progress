"""The worked example of README.md: 20 people answer twice, 8 change from no to yes, 1 from yes to no, 11 give the same answer.
Computes the 95% interval of Fay and Lumbard from their definition (their equations 7, 9 and 10), the interval that never switches,
and the exact chance that each covers the truth when 30% say yes before and 50% after. Standard library only.
P(T(2B-1) >= D) is computed by Simpson's rule over T, with the law of B as a binomial tail. Two step sizes must agree."""
from math import comb
def cdf_beta(p,q,u):
    """P(Beta(p,q) <= u) for whole p, q. Beta(0,q) is the constant 0 and Beta(p,0) the constant 1."""
    if u<0: return 0.0
    if u>=1 or p==0: return 1.0
    return sum(comb(p+q-1,i)*u**i*(1-u)**(p+q-1-i) for i in range(p,p+q))    # an empty sum is 0
def surv(D,x,m,n,a,N):
    """P(T(2B-1) >= D) with T ~ Beta(a, n+1-a) and B ~ Beta(x+1, m-x)"""
    B=lambda t: 1.0-cdf_beta(x+1,m-x,(1+D/t)/2)              # P(t(2B-1) >= D)
    if x==m: return 1.0-cdf_beta(a,n+1-a,D)                  # B = 1
    if a==n+1: return B(1.0)                                  # T = 1
    lo=abs(D); h=(1-lo)/N; s=0.0; c=n*comb(n-1,a-1)           # for |t| < |D| the event is certain if D < 0, impossible if D > 0
    if lo==0: return B(1.0)
    for i in range(N+1):
        t=lo+i*h; s+=(1 if i in(0,N) else 4 if i%2 else 2)*t**(a-1)*max(0.0,1-t)**(n-a)*B(t)
    return s*h/3*c+(cdf_beta(a,n+1-a,lo) if D<0 else 0.0)
def sign_p(x,m): return sum(comb(m,i) for i in range(x+1))/2**m      # P(Bin(m,1/2) <= x) = P(B >= 1/2)
def upper(x,m,n,al,switch,N=400):
    if x==m==n: return 1.0
    a=m if switch and sign_p(x,m)<=al else m+1
    lo,hi=-1.0,1.0
    for _ in range(40):
        D=(lo+hi)/2
        if surv(D,x,m,n,a,N)>al: lo=D
        else: hi=D
    return hi
def interval(x,m,n,al,switch,N=400): return -upper(m-x,m,n,al/2,switch,N),upper(x,m,n,al/2,switch,N)
if __name__=="__main__":
    n,x,m=20,8,9
    print(f"{n} pairs, {m} differ, {x} of them from no to yes. Estimate {(2*x-m)/n:+.2f}")
    pL=sign_p(m-x,m); print(f"exact sign test: one-sided p = {pL:.4f}, two-sided p = {2*pL:.4f}")
    for name,sw in (("Fay and Lumbard",True),("never switching",False)):
        I=interval(x,m,n,.05,sw); J=interval(x,m,n,.05,sw,1600)
        assert max(abs(I[0]-J[0]),abs(I[1]-J[1]))<1e-7
        print(f"{name}: 95% interval {J[0]:+.4f} to {J[1]:+.4f}")
    up,down=.25,.05          # shares changing from no to yes and from yes to no; 30% yes before, 50% after
    D=up-down
    for name,sw in (("Fay and Lumbard",True),("never switching",False)):
        cov=below=above=0.0
        for mm in range(n+1):
            for xx in range(mm+1):
                L,U=interval(xx,mm,n,.05,sw,100)
                assert min(abs(D-L),abs(D-U))>1e-5      # no limit so close to D that rounding could matter
                pr=comb(n,mm)*comb(mm,xx)*up**xx*down**(mm-xx)*(1-up-down)**(n-mm)
                if U<D: above+=pr
                elif L>D: below+=pr
                else: cov+=pr
        print(f"{name}: truth +0.20 (30% yes before, 50% after): covered with probability {cov:.4f}, above the interval {above:.4f}, below it {below:.4f}")
