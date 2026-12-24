"""n>10^6: R_n(b)<=free-walk risk. Horizons from free_table.txt up to T0=4194304, then blocks with exp(-(b^2/2)/cosh(L/4)^2) each,
until b>=4.5, then a closed argument (proof.md). Interval arithmetic (mpmath iv)."""
import sys
from fractions import Fraction as Fr
from normcert import Flow,iv,mp,ivf,Qiv
from stair import up
from files import data,out,exe,num
tab={}
for l in data('free_table.txt'):
    n,p,h,_=l.split(); tab[int(n),int(p)]=num(h)
ps=sorted({p for _,p in tab}); hs=sorted({n for n,_ in tab}); T0=hs[-1]; assert hs[0]==10**6 and T0==4194304
def below(p): q=[x for x in ps if x<=p]; return q[-1]
def cosh(x): return (iv.exp(x)+iv.exp(-x))/2
def tail(p,n):
    """upper bound for P(cross b sqrt t for some t in [T0,n], not before), b=p/1e6. m blocks of log-length L.
    Block [T,e^L T], X=e^{-(b^2/2)/cosh(L/4)^2}: new crossings have probability <= min(X, X*Phi(b tanh(L/4))+1.12/sqrt T) (proof.md, Lemma 5)"""
    best=None; R=iv.ln(iv.mpf(n)/T0); b=ivf(Fr(p,10**6)); m0=float(mp.mpf(R.b))*p/4e6
    for m in {max(1,int(m0)-1),max(1,int(m0)),int(m0)+1}:
        L=R/m; X=iv.exp(-b*b/2/cosh(L/4)**2); th=b*(1-1/cosh(L/4)**2)**(iv.mpf(1)/2) if L.a>0 else iv.mpf(0)
        zq=int(mp.ceil((th*10**6).b)); Y=X*(1-Qiv(Fr(min(zq,8*10**6),10**6)))   # sqrt(1-sech^2)=tanh
        if zq>8*10**6: Y=X
        tot=iv.mpf(0)
        for k in range(m):
            y=Y+iv.mpf('1.12')/iv.sqrt(T0*iv.exp(k*L)); tot+=(X.b if X.b<y.b else y.b)
        v=(tot*(1+iv.mpf(2)**-90)).b
        if best is None or v<best: best=v
    return best
def risk(p,n):
    q=below(p)
    if n<=T0: return Fr(min(tab[h,q] for h in hs if h>=n))
    v=iv.mpf(tab[T0,q])+tail(p,n); return Fr(int(mp.ceil((v*10**12).b)),10**12)
if __name__=='__main__':
    ALMIN=Fr(sys.argv[1])
    worst=0; steps=0
    nlo=10**6; i=0; hs2=hs[1:]
    while True:
        nhi=hs2[i] if i<len(hs2) else nlo*112//100
        i+=1; al=Fr(1,2)
        if Flow(nlo,al)>=4500000: break
        while al>ALMIN:
            p=Flow(nlo,al)
            if p>=4500000: break
            r=risk(p,nhi); a2=up(r); 
            if a2>=al: print('FAIL',nlo,nhi,float(al),p,float(r)); sys.exit(1)
            worst=max(worst,float(a2/al)); steps+=1; al=a2
        nlo=nhi
    print('ok: blocks',i-1,'steps',steps,'worst ratio',worst,'stopped at n=%.3e'%nlo)
    assert worst<1; print('ALL OK')      # closed end b>=4.5: proof.md, section 6
