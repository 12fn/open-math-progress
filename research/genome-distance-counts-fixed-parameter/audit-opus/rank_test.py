"""Own test of parameter.md section B: random G, own shifts, full column rank at eps=0 for all m>B*,
and the congruence claim at eps=U. Polynomials as dicts, elimination mod p.
Every box: independent columns, col sum<=q, entries>=0. P is the largest shift entry, M=dim*P."""
import random,itertools,sys
from math import factorial
p=(1<<61)-1
random.seed(5)
def det(m):
    if not m: return 1
    return sum((-1)**j*m[0][j]*det([r[:j]+r[j+1:] for r in m[1:]]) for j in range(len(m)))
def mul(a,b):
    o={}
    for x,c in a.items():
        for y,e in b.items():
            z=tuple(i+j for i,j in zip(x,y)); o[z]=o.get(z,0)+c*e
    return o
def rank(rows):
    piv={}
    for r in rows:
        r={k:v%p for k,v in r.items() if v%p}
        while r:
            i=max(r)
            if i not in piv:
                t=pow(r[i],-1,p); piv[i]={k:v*t%p for k,v in r.items()}; break
            t=r[i]
            for k,v in piv[i].items():
                w=(r.get(k,0)-t*v)%p
                if w: r[k]=w
                else: r.pop(k,None)
    return len(piv)
def run(G,b0,Mcap):
    dim,d=len(G),len(G[0]); q=max(sum(G[i][j] for i in range(dim)) for j in range(d))
    sh=set()
    for R in itertools.combinations(range(dim),d-1):
        c=[(-1)**j*det([G[i][:j]+G[i][j+1:] for i in R]) for j in range(d)]
        v=[sum(x*y for x,y in zip(g,c)) for g in G]
        if not any(v): continue
        s=sum(v) or next(x for x in v if x)
        if s<0: c=[-x for x in c]; v=[-x for x in v]
        sh.add((tuple(c),tuple(max(0,x) for x in v),tuple(max(0,-x) for x in v)))
    P=max(max(a+b) for c,a,b in sh); M=dim*P
    if M>Mcap: return None
    B1=sum(b0); C0=factorial(dim)*q**dim; Bs=B1+dim*q*C0*(B1+P+1)
    zero=(0,)*d; E=[tuple(int(i==j) for i in range(d)) for j in range(d)]
    V=[{zero:b0[i],**{E[j]:G[i][j] for j in range(d)}} for i in range(dim)]
    mons=[u for u in itertools.product(range(M+1),repeat=d) if sum(u)<=M]
    def fall(e,mv=zero):
        o={zero:1}
        for i in range(dim):
            for k in range(e[i]):
                f=dict(V[i]); f[zero]=f[zero]-k; o=mul(o,f)
        return o
    w=[(2*P+1)**(dim-1-i) for i in range(dim)]
    pre=[(c,a,b,fall(a),fall(b)) for c,a,b in sh]
    def rows(m,eps):
        h={zero:m-B1,**{E[j]:-sum(G[i][j] for i in range(dim)) for j in range(d)}}
        for u in mons:
            if sum(u)<M: yield mul(h,{u:1})
        for c,a,b,fa,fb in pre:
            for u in mons:
                if sum(u)+sum(a)<=M:
                    r=mul(fa,{u:1})
                    if eps and sum(a)==sum(b):
                        x=sum(i*(s-t) for i,s,t in zip(w,a,b)); assert x>0
                        g={zero:1}
                        for j in range(d):
                            for _ in range(u[j]): g=mul(g,{zero:c[j],E[j]:1})
                        for k,v2 in mul(fb,g).items(): r[k]=r.get(k,0)-pow(eps,x,p)*v2
                    yield r
    out=[]
    for m in (Bs+1,Bs+random.randrange(2,10**6)):
        for eps in (0,3): out.append(rank(rows(m,eps))==len(mons))
    low=[m for m in range(0,B1+12) if rank(rows(m,0))<len(mons)]
    return all(out),any(sum(a)==sum(b) for c,a,b in sh),M,len(mons),low
if __name__=="__main__":
    ok=n=ties=0
    while n<150:
        dim=random.choice((2,3,4)); d=random.randint(1,min(dim,3))
        G=[[random.choice((0,0,1,1,2)) for _ in range(d)] for _ in range(dim)]
        if d>1 and rank([dict(enumerate(x[i] for x in G)) for i in range(d)])<d or d==1 and not any(x[0] for x in G): continue
        r=run(G,[random.randrange(4) for _ in range(dim)],{1:30,2:20,3:12}[d])
        if r is None: continue
        n+=1; ok+=r[0]; ties+=r[1]
        if not r[0]: print("FAIL",G,r)
        if n%30==0: print(n,ok,"ties",ties,"last",r,flush=True)
    print("random boxes",n,"full rank past B*",ok,"with tied shifts",ties)
