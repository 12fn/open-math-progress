# direct optimum of the exact V (from the model) at huge M; 45 digits; integer counts; sizes 1..S
import sys
from mpmath import mp,mpf,sqrt,exp
from math import comb,gcd
mp.dps=45
class Mod:
    def __init__(s,M,nu,S=9,d=mpf(18)/25):
        s.M,s.S,s.d=M,S,d;s.f=f=nu/sqrt(mpf(M));ev=[]
        for k in range(1,S+1):
            for a in range(k+1):
                l=(d/f)**a*((1-d)/(1-f))**(k-a)
                if l>1: ev.append((l,k,comb(k,a)*f**a*(1-f)**(k-a)))
        ev.sort(key=lambda t:-t[0]);s.lv=[]
        cum=[mpf(0)]*(S+1)
        for l,k,pr in ev:
            old=mp.log1p(-cum[k]);cum[k]+=pr;s.lv.append((l,k,mp.log1p(-cum[k])-old))
    def V(s,c):  # E_0 max(1, max ratio) = sum l*(P(all below previous) - P(all below))
        lg=mpf(0);prev=mpf(1);t=mpf(0)
        for l,k,dl in s.lv:
            if c[k]:
                lg+=c[k]*dl;now=mp.exp(lg);t+=l*(prev-now);prev=now
        return t+prev
def climb(m,c):
    S=m.S;v=m.V(c);mv=[]
    for a in range(1,S+1):
        for b in range(0,S+1):
            for x in range(1,a+1):
                if b+x<=S and a-x!=b:
                    e=[0]*(S+1);e[a]-=1;e[b]-=1;e[a-x]+=1;e[b+x]+=1;e[0]=0
                    if any(e) and e not in mv: mv.append(e)
    # share-preserving mass moves: s sites of size t <-> t sites of size s
    for a in range(1,S+1):
        for b in range(1,S+1):
            if a!=b: g=gcd(a,b);e=[0]*(S+1);e[a]-=b//g;e[b]+=a//g;mv.append(e)
    st=max(1,m.M//8)
    while True:
        imp=False
        for e in mv:
            while True:
                n=[x+st*y for x,y in zip(c,e)]
                if min(n)<0: break
                w=m.V(n)
                if w>v: c,v,imp=n,w,True
                else: break
        if not imp:
            if st==1: return v,c
            st=max(1,st//3)
def run(M,nu):
    m=Mod(M,mpf(nu));best=None;res=[]
    for s in ((3,),(2,),(2,3,4),(1,5),(9,1)):
        c=[0]*(m.S+1);left=M
        for k in s: c[k]=(M//len(s))//k;left-=c[k]*k
        c[1]+=left;res.append(climb(m,c))
    res.sort(reverse=True);v,c=res[0]
    T1=sum(c[k]*(k-1) for k in range(1,m.S+1))/M;T3=sum(c[k]*(k-3) for k in range(4,m.S+1))/M
    print(M,nu,'V/M',mp.nstr(v/M,12),'counts',c[1:],'T1 %.6f T3 %.6f'%(T1,T3),'starts agree to',mp.nstr((res[0][0]-res[-1][0])/M,2),flush=True)
    return c
def ps(c): return [(k,c[k]) for k in range(len(c)-1,0,-1) if c[k]]
def inc(a,b):  # sum of (v_i-t)^+ criterion is equivalent for equal totals: compare for every integer t
    d=[sum((k-t)*(x-y) for k,(x,y) in enumerate(zip(a,b)) if k>t) for t in range(0,len(a))]
    return min(d)<0<max(d)
if __name__=='__main__':
    for M in map(int,sys.argv[1:]):
        a=run(M,'0.25');b=run(M,'1');print('  incomparable',inc(a,b),flush=True)
