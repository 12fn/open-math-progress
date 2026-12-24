"""Formula G for n>10^6, ALL alpha: R_n(b)<=free-walk risk<=P_0(b; horizon<=T0)+Lemma 5 blocks on [T0,n]; staircase in alpha down to b>=11.
Reads freeG_table.txt (program freeG: floor -14 sqrt t). Blocks in n: horizons up to T0, then ln n multiplied by 1.01, until G(n,1/2)>=11. Interval arithmetic."""
import sys
from fractions import Fraction as Fr
from bisect import bisect_right
from normcert import iv,mp,ivf,Qiv
from stairG import upr
from gform import Gl,BMAX
from files import data,out,exe,num
if not __debug__: sys.exit("run without -O")
tab={}
for l in data('freeG_table.txt'):
    n,p,h,_=l.split(); tab[int(n),int(p)]=num(h)
ps=sorted({p for _,p in tab}); hs=sorted({n for n,_ in tab}); T0=hs[-1]; assert hs[0]==10**6 and T0==4194304 and len(tab)==len(ps)*len(hs)
lnT=iv.ln(iv.mpf(T0))
def tail(p,l2):
    """upper bound for P(first crossing in (T0,e^l2]), p<=11e6: m equal blocks (Lemma 5). Either m*X, or the second bound for all blocks (geometric series for 1.12/sqrt T)"""
    R=iv.mpf(l2)-lnT; b=ivf(Fr(p,10**6)); m0=int(float(mp.mpf(R.b))*p/4e6); best=None
    for m in {max(1,m0),m0+1,2*m0+1}:
        L=R/m; u=L/4; c=(iv.exp(u)+iv.exp(-u))/2; X=iv.exp(-b*b/2/c**2); th=b*(1-1/c**2)**(iv.mpf(1)/2)
        zq=int(mp.ceil((th*10**6).b)); v1=m*X
        if zq<8*10**6:
            Y=X*(1-Qiv(Fr(zq,10**6))); v2=m*Y+iv.mpf('1.12')/iv.sqrt(iv.mpf(T0))/(1-iv.exp(-L/2)); v1=v1 if v1.b<v2.b else v2
        if best is None or v1.b<best: best=v1.b
    return best
def prod(p,l2,P0):
    """upper bound for P(crossing by e^l2) by Harris' inequality: 1-(1-P0)(1-q)^m, q=min(X, X Phi(b tanh(L/4))+Q(b)+1.12/sqrt T0) (proof.md, Lemma 6)"""
    R=iv.mpf(l2)-lnT; b=ivf(Fr(p,10**6)); best=iv.mpf(1).b; m0=int(float(mp.mpf(R.b))*p/4e6)
    for m in {max(1,(m0*k)//4) for k in range(1,9)}|{m0+1}:
        L=R/m; u=L/4; c=(iv.exp(u)+iv.exp(-u))/2; X=iv.exp(-b*b/2/c**2); th=b*(1-1/c**2)**(iv.mpf(1)/2); zq=int(mp.ceil((th*10**6).b)); q=X
        if zq<8*10**6:
            q2=X*(1-Qiv(Fr(zq,10**6)))+Qiv(Fr(min(p,9*10**6),10**6))+iv.mpf('1.12')/iv.sqrt(iv.mpf(T0)); q=q if q.b<q2.b else q2
        v=1-(1-iv.mpf(P0))*iv.exp(m*iv.ln(1-q)); best=min(best,v.b)
    return best
def risk(p,i,l2):
    q=ps[bisect_right(ps,p)-1]; assert q<=p
    if i<len(hs)-1: return Fr(tab[hs[i+1],q])
    v=(iv.mpf(tab[T0,q])+tail(p,l2)).b; v=min(v,prod(p,l2,tab[T0,q])) if p<5*10**6 else v; m,e=mp.frexp(v); return Fr(int(mp.ceil(m*2**60)))*Fr(2)**(int(e)-60)
if __name__=='__main__':
    worst=0; steps=0; i=0; l=iv.ln(iv.mpf(10**6)); fails=0
    while Gl(l,Fr(1,2))<BMAX:
        if i<len(hs)-1: l2=iv.ln(iv.mpf(hs[i+1]))
        else: l2=iv.mpf(mp.mpf((iv.mpf(l.a)*Fr(101,100).numerator/100).a))
        al=Fr(1,2)
        while True:
            p=Gl(iv.mpf(l.a),al)
            if p>=BMAX: break
            a2=upr(risk(p,i,l2.b))
            if a2>=al: print('FAIL ln n=%.4f..%.4f'%(float(mp.mpf(l.a)),float(mp.mpf(l2.b))),float(al),p,float(a2)); fails+=1; break
            worst=max(worst,float(a2/al)); steps+=1; al=a2
        if fails>25: sys.exit(1)
        l=l2; i+=1
    print('blocks',i,'steps',steps,'fails',fails,'worst ratio',worst,'end ln n=',mp.nstr(mp.mpf(l.a),8)); assert not fails; print('ALL OK')
