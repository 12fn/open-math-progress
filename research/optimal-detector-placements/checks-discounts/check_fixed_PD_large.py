"""Exact certificate check for discounts-and-large-numbers.md, Theorem 4 (one fixed P_D, every M >= M0).
Rational arithmetic with rational enclosures of exp; standard library only.
usage: check_fixed_PD_large.py certificates/fixed_PD_large.json [--plant]"""
import sys,json
from fractions import Fraction as Q
from math import comb,isqrt
def R(x,up,n=10**40):            # outward rounding
    k=x.numerator*n//x.denominator; return Q(k+1 if up else k,n)
def expneg(x):                    # enclosure of exp(-x), x>=0: 1/exp(x) with Taylor remainder
    assert 0<=x<=8; t=s=Q(1)
    for k in range(1,80): t=R(t*x/k,False); s+=t
    lo=s; hi=s+Q(80,10**40)*3000+Q(1,10**30)   # rounding losses and tail (x<=8, k>=80) are far below 1e-30
    return R(1/hi,False),R(1/lo,True)
def sqrt_up(x,n=10**20): return Q(isqrt(x.numerator*n*n//x.denominator)+1,n)
class W:
    def __init__(s,d,nu): s.d,s.p,s.nu,s.th=d,1-d,nu,nu*nu
    def g(s,k): return sum(comb(k,j)*s.d**j*s.p**(k-j) for j in range(3,k+1))/k
    def lam(s,a,u): return sum(x*Q(k-1,2) for k,x in a.items() if k<=u)
    def prep(s,a):                # weights d p^(u-2) for u=2,3 and p^2 for all u>=4 together
        assert set(a)<={1,2,3,4} and sum(a.values())==1 and min(a.values())>=0
        s.e={u:expneg(s.th*s.lam(a,u)) for u in (2,3,4)}
    def val(s,a,up):
        s.prep(a); i=0 if up else 1   # upper value of W needs lower exp
        S=s.d*s.e[2][i]+s.d*s.p*s.e[3][i]+s.p**2*s.e[4][i]
        return sum(x*s.g(k) for k,x in a.items())+s.d**2/s.th*(1-S)
    def grad(s,k,up):             # after prep
        i=1 if up else 0
        if k==1: return Q(0)
        tail=s.p**(k-2)*s.e[4][i] if k>=4 else sum(s.d*s.p**(u-2)*s.e[u][i] for u in range(k,4))+s.p**2*s.e[4][i]
        return s.g(k)+s.d**2*Q(k-1,2)*tail
def tau(name,k): return Q(k-1,k) if name=="T1" else Q(max(k-3,0),k)
def errors(w,ref,M):
    """upper bound for eps_U+eps_L+3/M; every term decreases in M"""
    d,p,nu,th=w.d,w.p,w.nu,w.th; r=sqrt_up(Q(1,M)); f=nu*r
    assert f<=Q(1,10)
    flo=nu*Q(isqrt(10**40//M),10**20)
    eU=d/(flo*M)+d*d/th*p*f/(d-f)+d*d*th/M*(Q(3,2)/d**3-1/d**2)
    eL=2*d*d*f*w.lam(ref,4)+nu**3*r*(ref.get(3,0)/Q(3)+ref.get(4,0))*(Q(1,2)+Q(9,M))
    return eU+eL+Q(3,M)
def check(c,verbose=True):
    d=Q(c["PD"]); T={"T1":Q(c["t1"]),"T3":Q(c["t3"])}; M0=c["M0"]; need={("P","T1","<="),("P","T3",">="),("Q","T1",">="),("Q","T3","<=")}
    for cl in c["claims"]:
        pt=c["points"][cl["point"]]; w=W(d,Q(pt["nu"])); ref={int(k):Q(x) for k,x in pt["ref"].items()}
        if not set(ref)<={2,3,4}: return False
        lower=w.val(ref,False)-errors(w,ref,M0)
        a={int(k):Q(x) for k,x in cl["at"].items()}; l=Q(cl["lam"]); sg=-1 if cl["wrong"]=="<=" else 1
        if not 0<=l<Q(1,3): return False
        v=w.val(a,True)-sum(x*w.grad(k,False) for k,x in a.items())
        S0=60; m=max(w.grad(k,True)+sg*l*tau(cl["T"],k) for k in range(1,S0))
        m=max(m,l+Q(1,S0))                 # all sizes s>=S0: dW/ds<=1/s and 0<=tau<=1
        up=v+m-sg*l*T[cl["T"]]
        if verbose: print(f"{cl['point']}: shares with {cl['T']} {cl['wrong']} {T[cl['T']]}: W <= {float(up):.9f} < {float(lower):.9f} (margin {float(lower-up):.2e})")
        if up>=lower: return False
        need.discard((cl["point"],cl["T"],cl["wrong"]))
    return not need
if __name__=="__main__":
    c=json.load(open(sys.argv[1])); ok=check(c); print(f"P_D = {c['PD']}, nu = {c['points']['P']['nu']} and {c['points']['Q']['nu']}:","VERIFIED for all M >=" if ok else "REJECTED",c["M0"])
    if "--plant" in sys.argv:
        import copy; n=0
        def bad(fn):
            global n
            x=copy.deepcopy(c); fn(x); assert not check(x,False); n+=1
        bad(lambda x:x.update(M0=3*10**7)); bad(lambda x:x.update(t1="653/1000")); bad(lambda x:x.update(t1="649/1000")); bad(lambda x:x.update(t3="1/30")); bad(lambda x:x.update(t3="1/1000"))
        for i in range(4): bad(lambda x:x["claims"].pop(i)); bad(lambda x:x["claims"][i].update(lam="0"))
        bad(lambda x:x["points"]["Q"].update(ref={"3":"1"})); print(n,"damaged certificates rejected")
    sys.exit(not ok)
