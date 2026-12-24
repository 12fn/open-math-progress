"""Theorem E: (1) the reduction to (I1), (I2) agrees exactly with the card game played from the definition (batch_exact.py), 40 random cases for one good and one bad arm; (2) (I1), (I2) hold in 200,000 random floating-point trials."""
import sys,random,itertools
if sys.flags.optimize: sys.exit('refuses to run under python -O')
if len(sys.argv)!=1: sys.exit('usage: three_rounds_link.py (no arguments)')
from fractions import Fraction as F
from batch_exact import first_moves
def S(a,b,T,cards,lo):
    tot=0
    for u,x,y in itertools.permutations(cards):
        r=0
        for st,s in (((a*u,b,T),-1),((a,b*u,T),1)):
            m=lo(st);k=st.index(m);R=[st[i] for i in range(3) if i!=k]; r+=s*(x*m+lo((R[0]*x,R[1]*y,m)))
        tot+=(a-b)*u+x*(a-b)*(u-1)+r
    return tot
rnd=random.Random(5); linked=nonzero=0
for _ in range(40):
    w=sorted([F(rnd.randint(1,30),rnd.randint(1,9)) for _ in range(3)],reverse=True); t=w.pop(rnd.randrange(3)); a,b=w; d=[F(rnd.randint(1,30),rnd.randint(1,20)) for _ in range(5)]
    v=first_moves((a,b,t),(1,0,0),d,(2,2,2)); got=v[(0,2)]-v[(1,2)]
    mine=F(0)
    for i in range(5):
        rest=d[:i]+d[i+1:]
        for tr in itertools.combinations(rest,3): mine+=S(a,b,t*d[i],tr,min)/(5*4*6)
    assert got==mine,('gains',got,mine); linked+=1; nonzero+=got!=0
    # one bad arm: weights of 'i bad' v=1/w, cards 1/d, common factor
    v=first_moves((a,b,t),(0,1,0),d,(2,2,2)); got=v[(0,2)]-v[(1,2)]
    P=a*b*t
    for x in d: P*=x
    mine=F(0); e=[1/x for x in d]
    for i in range(5):
        rest=e[:i]+e[i+1:]
        for tr in itertools.combinations(rest,3): mine-=S(1/a,1/b,e[i]/t,tr,max)/(5*4*6)
    # every play is measured with the final product of all cards; the gain of a play is (total - v_i) * P
    assert got==mine*P,('costs',got,mine*P); linked+=1; nonzero+=got!=0
assert linked==80 and nonzero>40; print('link ok:',linked,'games,',nonzero,'with a difference that is not 0')
import math
good=0
for _ in range(200000):
    a,b,T,*c=[math.exp(rnd.gauss(0,rnd.choice((.2,1,3)))) for _ in range(6)]; a,b=max(a,b),min(a,b)
    s=S(a,b,T,c,min); q=S(b,a,T,c,max); z=max(a,b,T)*max(1,*c)**2
    assert s>=-1e-9*z and q<=1e-9*z,(a,b,T,c,s,q)       # written so that nan fails
    good+=1
assert good==200000; print('pass')
