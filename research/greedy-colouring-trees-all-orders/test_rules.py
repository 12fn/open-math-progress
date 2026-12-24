"""Direct test of the rules on whole trees, independent of check.py: Q(T) from exact polynomials (Fractions).
For random trees R and random rules: value(T) - sum p value(T') must be positive. value = n e^-2 - Q."""
import json, math, random, sys, time, os
from fractions import Fraction as F
from functools import lru_cache
H=os.path.dirname(os.path.abspath(__file__)); CT=json.load(open(H+'/certificate.json')); L=math.exp(-2)
def mul(a,b):
    r=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): r[i+j]+=x*y
    return r
def add(a,b,s=1):
    n=max(len(a),len(b)); return [(a[i] if i<len(a) else 0)+s*(b[i] if i<len(b) else 0) for i in range(n)]
I=lambda a:[F(0)]+[x/(i+1) for i,x in enumerate(a)]; J1=lambda a:sum(x/(i+1) for i,x in enumerate(a)); one=[F(1)]
class Tree:
    """adjacency lists; vertex 0 is a leaf or any vertex"""
    def __init__(s): s.ad=[]
    def new(s): s.ad.append([]); return len(s.ad)-1
    def join(s,a,b): s.ad[a].append(b);s.ad[b].append(a)
    def hang(s,v,text):
        """hang the branch given by nested brackets at vertex v"""
        stack=[v]
        for ch in text:
            if ch=='(': w=s.new(); s.join(stack[-1],w); stack.append(w)
            else: stack.pop()
    def Q(s):
        memo={}
        def msg(w,v): # message of w to v: (P(colour 1 before t), P(colour 2 before t))
            if (w,v) not in memo:
                X=Y=Z=one
                for u in s.ad[w]:
                    if u!=v: a,b=msg(u,w); X=mul(X,add(one,a,-1));Y=mul(Y,add(one,b,-1));Z=mul(Z,add(add(one,a,-1),b,-1))
                memo[w,v]=(I(X),I(add(Y,Z,-1)))
            return memo[w,v]
        q=F(0)
        for v in range(len(s.ad)):
            X=Y=Z=one
            for u in s.ad[v]: a,b=msg(u,v); X=mul(X,add(one,a,-1));Y=mul(Y,add(one,b,-1));Z=mul(Z,add(add(one,a,-1),b,-1))
            q+=1-J1(X)-J1(Y)+J1(Z)
        return q
    def val(s): return len(s.ad)*L-float(s.Q())
    def copy(s): t=Tree(); t.ad=[x[:] for x in s.ad]; return t
def rnd(n,rng):
    t=Tree(); t.new(); mode=rng.random()
    for _ in range(n-1):
        w=rng.randrange(len(t.ad)) if mode<.5 else (0 if rng.random()<.6 else rng.randrange(len(t.ad))); v=t.new(); t.join(w,v)
    return t
if __name__=='__main__':
    sys.setrecursionlimit(10000); rng=random.Random(int(sys.argv[2]) if len(sys.argv)>2 else 1); T0=time.time(); lim=float(sys.argv[1]) if len(sys.argv)>1 else 60; low=(9,'');cnt=0
    t=Tree(); c=t.new(); [t.hang(c,x) for x in ('()','(())','(())')]; print('Q(1,2,2) =',t.Q(),' value - (6/e^2-13/24) = %.1e'%(t.val()-6*L+13/24))
    P=[(('pair',a,b),[(q,m) for q,m in ks]) for a,b,ks,w,o in CT['pairs']]; S=[(('root',s),[(q,m) for q,m in ks]) for s,ks,w,o in CT['roots']]
    P=[x for x in P if len(x[0][1])+len(x[0][2])<44]; S=[x for x in S if len(x[0][1])<40]; hist=[]
    while time.time()-T0<lim:
        k,ks=rng.choice(P if rng.random()<.5 else S); R=rnd(rng.choice([1,2,3,4,5,6,7,8]),rng)
        def build(arms):
            t=R.copy()
            for a in arms: t.hang(0,a)
            return t.val()
        # pair rule: vertex 0 of R is the vertex u that carries the arms (R needs a further vertex); root rule: S hangs at vertex 0
        if k[0]=='pair' and len(R.ad)<2: continue
        d=build(k[1:])-sum(m/2**20*build(q) for q,m in ks); cnt+=1; hist.append(d)
        if d<low[0]: low=(d,k,[len(x) for x in R.ad])
    hist.sort(); print('tests',cnt,'smallest difference %.6f'%low[0],low[1:],' five smallest',['%.5f'%x for x in hist[:5]])
