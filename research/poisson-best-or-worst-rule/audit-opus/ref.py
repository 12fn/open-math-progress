# Independent referee checks. python-flint ball arithmetic (rigorous signs), own code.
from flint import arb, ctx, fmpq, fmpz, fmpq_poly
from math import comb, factorial
import sys
ctx.prec=1400   # ~420 digits: gap s_l - tau_l is ~ (2/e)^l
def D(l,x,full=False,bonus=True):
    """sum_{j>=l}(j+1-2l) x^j/(j! j(j-1)); full=True starts at j=2. Rigorous tail added. Scaled by exp(-x)."""
    s=arb(0); p=(-x).exp(); j=0; start=2 if full else l
    lim=int(float(x))*3+1500
    for j in range(1,lim):
        p=p*x/j
        if j>=start: s+=p*(j+1-2*l)/(j*(j-1))
    # omitted: terms <= p_j/ j , ratio<1/2
    tail=2*p*x/lim
    s+=arb(0,float(tail.abs_upper())*1.01+1e-300) if False else arb(0,tail.abs_upper())
    if l==2 and bonus and not full: s-=x*(-x).exp()/2
    return s
def root(l,full=False,guess=None,digits=330):
    f=lambda x:D(l,x,full)
    # float-ish Newton/secant at full precision, then rigorous bracket
    z=2*l+1; x0=arb(guess if guess is not None else z+4/z); x1=x0+arb(2)**-20
    f0,f1=f(x0).mid(),f(x1).mid()
    for _ in range(30):
        if f1==f0: break
        x2=(x1-f1*(x1-x0)/(f1-f0)).mid(); x0,f0=x1,f1; x1=x2; f1=f(x1).mid()
        if abs(x1-x0)<arb(10)**-(digits+10): break
    e=arb(10)**-digits
    assert f(x1-e)<0 and f(x1+e)>0,(l,full)
    return x1
if __name__=='__main__':
    arb_str=lambda a,n=18:a.str(n,radius=False)
    guess={2:4.83,3:6.6,4:8.75,5:10.86,6:12.95,7:14.99}
    print("== tau_l, strip, expansion error, surrogate gap")
    rows=[tuple(map(int,s.split())) for s in open(sys.argv[1])]
    Q=10**32; tau={}
    ls=[2,3,4,5,6,7,8,9,10,12,15,16,20,27,28,50,100,150,203,204,300,400,600,800,1000]
    pi=arb.pi(); e1=arb(1).exp()
    for l in ls:
        t=root(l,guess=guess.get(l)); tau[l]=t; z=arb(2*l+1)
        u=2*l if l<=7 else 2*l+1
        assert u<t and t<u+1
        if l<=203: 
            a=dict(rows)[l]; assert arb(a)/Q<t and t<arb(a+1)/Q
        e3=(t-z-4/z-20/z**2-120/z**3)*z**4
        P=4/z+20/z**2+120/z**3+872/z**4+7536/z**5
        e5=(t-z-P)*z**6
        s=root(l,full=True,guess=float(t)+1e-9 if l>40 else float(t)+.3 if l>=3 else 4.0)
        if l>=3: assert t<s and s<2*l+2 and s>2*l+1
        gap=(s-t)/(4/(2*pi*e1).sqrt()*arb(l).sqrt()*(2/e1)**l)
        print(l,arb_str(t),'err*z^4',arb_str(e3,8),'(d-P)z^6',arb_str(e5,8),'gap ratio',arb_str(gap,10),'l*(ratio-1)',arb_str((gap-1)*l,6),flush=True)
