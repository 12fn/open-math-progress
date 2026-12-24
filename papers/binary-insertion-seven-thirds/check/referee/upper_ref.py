# Transfer graph on literal suffix strings, without minimization. Needs numpy.
import numpy as np
from fractions import Fraction as F
D='../'
def need(ok,what=""):
    if not ok: raise SystemExit("CHECK FAILED "+str(what))
def crit(w):
    best=F(0)
    n=len(w)
    for p in range(1,n):
        run=0
        for i in range(n-p):
            run=run+1 if w[i]==w[i+p] else 0
            if run: best=max(best,F(run+p,p))
    return best
def fac(w,p): return all(w[i]==w[i+p] for i in range(len(w)-p))
class Auto:
    def __init__(s,words):
        s.f=set(words); s.pre={w[:i] for w in words for i in range(len(w))}|{''}; s.m={}; s.L=max(map(len,words),default=0)
    def step(s,q,c):
        k=(q,c)
        if k not in s.m:
            x=q+c; r=None
            if not any(x[i:] in s.f for i in range(len(x))):
                while x not in s.pre: x=x[1:]
                r=x
            s.m[k]=r
        return s.m[k]
    def run(s,q,w):
        for c in w:
            q=s.step(q,c)
            if q is None: return None
        return q
def flip(c): return '1' if c=='0' else '0'
def reps(b,t): # base, replacement
    base=b if t in '13' else b+b
    return base,{'3':b+b,'4':b+flip(b)+b}.get(t)
class Graph:
    def __init__(g,mode,small,long_):
        g.B=Auto(small); g.R=Auto(long_); g.mode=mode; g.id={}; g.E=[]
        g.cr={'1':0,'2':0,'3':1 if mode=='I' else 2,'4':1}
    def start(g): return ('0','','',frozenset())
    def next(g,v,t):
        b,r,o,H=v
        r2=g.R.step(r,t)
        if r2 is None: return None
        base,rep=reps(b,t)
        o2=g.B.run(o,base)
        if o2 is None: return None
        N=set()
        for h in H:
            x=g.B.run(h,base)
            if x is None: return None
            N.add(x)
        if rep:
            for h in ([o]+list(H) if g.mode=='I' else [o]):
                x=g.B.run(h,rep)
                if x is None: return None
                N.add(x)
        N.discard(o2)
        return (flip(b),r2,o2,frozenset(N))
    def build(g):
        s=g.start(); g.id={s:0}; st=[s]; E=[]
        for v in st:
            for t in '1234':
                w=g.next(v,t)
                if w is None: continue
                if w not in g.id: g.id[w]=len(st); st.append(w)
                E.append((g.id[v],g.id[w],g.cr[t],1 if t in '13' else 2))
        g.E=np.array(E,dtype=np.int64); g.n=len(st)
    def potential(g,a,b):
        E=g.E; o=np.argsort(E[:,1],kind='stable'); E=E[o]; u=E[:,0]; v=E[:,1]; s=b*E[:,2]-a*E[:,3]
        idx=np.flatnonzero(np.r_[True,v[1:]!=v[:-1]]); tv=v[idx]
        h=np.zeros(g.n,dtype=np.int64)
        for it in range(200000):
            c=np.maximum.reduceat(h[u]+s,idx); n=np.maximum(h[tv],c)
            if (n==h[tv]).all(): break
            h[tv]=n
        else: return None,it
        need((h[v]>=h[u]+s).all() and h.min()>=0,'potential')
        return h,it
    def cycle(g,c):
        v=g.start(); seen={}; W=B=0; k=0
        while v not in seen:
            seen[v]=(W,B); 
            for t in c:
                v=g.next(v,t); need(v is not None,('reject',k))
                W+=g.cr[t]; B+=1 if t in '13' else 2
            k+=1
        w0,b0=seen[v]; return F(W-w0,B-b0),k
def load(mode,thr,uselong):
    i=mode
    sm=[l.strip() for l in open(D+f'words_{i}.txt')]; lo=[]
    for w in sm: need(set(w)<=set('01'),w)
    keep=[w for w in sm if crit(w)>=thr]
    if uselong:
        need(len(keep)==len(sm),'some binary exclusion below threshold')
        for l in open(D+f'runs_{i}.txt'):
            s,u,a,r,p=l.split(); a,r,p=int(a),int(r),int(p)
            need(len(s)==len(u) and set(u)<=set('12') and '4' not in s,s)
            need(all(x==y or (x=='3' and y in '12') for x,y in zip(s,u)),s)
            if mode=='S': need(sum(x=='3' and y=='2' for x,y in zip(s,u))<=1,s)
            w='';b='0'
            for c in u: w+=b*int(c); b=flip(b)
            w=w[a:len(w)-r]; need(fac(w,p) and F(len(w),p)>=thr,s)
            lo.append(s)
    return keep,lo
if __name__=='__main__':
    jobs=[('I',F(397,170),F(3,29),open(D+'cycle_I.txt').read().strip(),True),('S',F(1541,660),F(376,1379),open(D+'cycle_S.txt').read().strip(),True)]
    for l in open(D+'caps.txt'):
        m,a,b,c,d,cy=l.split(); jobs.append((m,F(int(a),int(b)),F(int(c),int(d)),cy,False))
    for mode,thr,mean,cy,ul in jobs:
        sm,lo=load(mode,thr,ul); g=Graph(mode,sm,lo); g.build()
        h,it=g.potential(mean.numerator,mean.denominator); need(h is not None,'no potential'); c=g.cycle(cy); need(c[0]==mean,'cycle')
        print(mode,'thr',thr,'binary',len(sm),'run',len(lo),'states',g.n,'edges',len(g.E),'mean',mean,'potential max',int(h.max()),'at the start',int(h[0]),'iters',it,'cycle mean',str(c[0]),flush=True)
