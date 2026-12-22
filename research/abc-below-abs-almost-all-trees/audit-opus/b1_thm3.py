"""Exact generating function of ALL trees of max degree <=4 with Theta>=0 (unlabelled U via cycle index + dissymmetry on
the skeleton; labelled L by dropping powers >=2), with no use of inequality (8).  Only pruning fact: an open slot on a
degree-i vertex can add at most a_i=f(1,i) (checked as a fixed point below).
key=(score int*1e25, a, m_1..m_24): term x^a prod (x^h/(1-x^h))^{m_h}."""
import sys, json, math
from fractions import Fraction as Q
from math import isqrt, factorial, comb
from collections import defaultdict
SC=10**25
MM=24
def f(i,j): return isqrt(SC*SC*(i+j-2)//(i*j))-isqrt(SC*SC*(i+j-2)//(i+j))
a={i:f(1,i) for i in(3,4)}; b={i:f(2,i) for i in(3,4)}; f12=f(1,2)
# fixed point: best item on slot of degree i is a_i
for i in (3,4):
    assert b[i]+f12<a[i]
    for k in (3,4):
        assert max(f(i,k),b[i]+b[k])+(k-1)*a[k]<a[i]
def powkey(k,h):
    m=[0]*(MM+1)
    for j in range(1,MM+1):
        if k[1+j]:
            if j*h>MM: raise SystemExit('power overflow')
            m[j*h]=k[1+j]
    return (k[0]*h,k[1]*h,*m[1:])
def mul(A,B,cut,out):
    """add A*B to out, keep score>=cut"""
    BL=sorted(B.items(),key=lambda t:-t[0][0])
    for k,v in A.items():
        for l,u in BL:
            if k[0]+l[0]<cut: break
            out[tuple(map(int.__add__,k,l))]+=v*u
def run(label,NB):
    e={i:[defaultdict(lambda:defaultdict(Q)) for r in range(i+1)] for i in(3,4)}
    for i in e: e[i][0][0][(0,)*(MM+2)]=Q(1)
    item={i:defaultdict(dict) for i in(3,4)}; pl={i:{} for i in(3,4)}
    for i in item: item[i][0]={(a[i],1)+(0,)*MM:Q(1),(b[i]+f12,1,1)+(0,)*(MM-1):Q(1)}
    itemh={i:{h:defaultdict(dict) for h in(1,2,3,4)} for i in(3,4)}
    for N in range(0,NB+1):
        if N>0:
            for i in(3,4):
                pl[i][N]={(k[0],k[1]+1)+k[2:]:v for k,v in e[i][i-1][N-1].items() if k[0]+a[i]>=0}
            for i in(3,4):
                d=defaultdict(Q)
                for k in(3,4):
                    for t,v in pl[k][N].items():
                        for sc,m in((f(i,k),0),(b[i]+b[k],1)):
                            if t[0]+sc+(i-1)*a[i]>=0: d[(t[0]+sc,t[1],t[2]+m)+t[3:]]+=v
                item[i][N]=d
        for i in(3,4):
            for h in ((1,) if label else (1,2,3,4)):
                if h*N<=NB:
                    itemh[i][h][h*N]={powkey(k,h):v for k,v in item[i][N].items()} if h>1 else item[i][N]
        for i in(3,4):
            for r in range(1,i+1):
                out=defaultdict(Q)
                for h in ((1,) if label else range(1,r+1)):
                    for n1 in range(0,N+1):
                        A=itemh[i][h].get(n1); B=e[i][r-h].get(N-n1)
                        if A and B: mul(B,A,-(i-r)*a[i],out)
                e[i][r][N]={k:v/r for k,v in out.items()}
        print('nb',N,{i:len(pl[i].get(N,())) for i in pl},file=sys.stderr,flush=True)
        if N>2 and not pl[3][N] and not pl[4][N]: break
    free=defaultdict(Q)
    for i in(3,4):
        for N in e[i][i]:
            for k,v in e[i][i][N].items():
                if k[0]>=0: free[(k[0],k[1]+1)+k[2:]]+=v
    allp={i:defaultdict(Q) for i in(3,4)}
    for i in pl:
        for N in pl[i]:
            for k,v in pl[i][N].items(): allp[i][k]+=v
    for i in(3,4):
        for k in(3,4):
            for sc,m in((f(i,k),0),(b[i]+b[k],1)):
                neg=defaultdict(Q)
                mul(allp[i],{(t[0]+sc,t[1],t[2]+m)+t[3:]:v for t,v in allp[k].items()},0,neg)
                for q,v in neg.items(): free[q]-=v/2
        if not label:
            for t,v in allp[i].items():
                p=powkey(t,2)
                if p is None: raise SystemExit('power overflow')
                for sc,m in((f(i,i),0),(2*b[i],1)):
                    if p[0]+sc>=0: free[(p[0]+sc,p[1],p[2]+m)+p[3:]]+=v/2
    free={k:v for k,v in free.items() if v}
    return free
def series(free,N):
    g=defaultdict(Q)
    for k,v in free.items(): g[k[1:]]+=v
    tot=[Q(0)]*(N+1)
    for (A,*m),v in g.items():
        s=[0]*(N+1)
        if A>N: continue
        s[A]=1
        for h in range(1,MM+1):
            for _ in range(m[h-1]):
                for n in range(N,-1,-1): s[n]=s[n-h] if n>=h else 0
                for n in range(h,N+1): s[n]+=s[n-h]
        for n in range(N+1):
            if s[n]: tot[n]+=v*s[n]
    return tot
if __name__=='__main__':
    import pickle
    for label in (True,False):
        fr=run(label,24)
        print('L' if label else 'U','states',len(fr),'min |score| of kept terms',min(abs(k[0]) for k in fr)/SC)
        g=defaultdict(Q); pos=defaultdict(Q)
        for k,v in fr.items(): g[k[2:]]+=v
        mx=max(sum(m) for m in g); lead={m:str(v) for m,v in g.items() if sum(m)==mx}
        print(' max number of length variables',mx,{tuple(x for x in m if x):v for m,v in lead.items()})
        print(' scores in top class',{float(k[0])/SC for k in fr if sum(k[2:])==mx},'a',{k[1] for k in fr if sum(k[2:])==mx})
        K=Q(1,factorial(10)*factorial(8)*2**8)/(6**10 if label else 1)
        print(' leading constant / claimed K =',g[(18,)+(0,)*(MM-1)]/factorial(17)/K)
        t=series(fr,1200)
        pickle.dump([str(x) for x in t],open('thm3_%s.pkl'%('L' if label else 'U'),'wb'))
        for n in range(1,1201): t[n]+=Q(1,2) if label and n>1 else (1 if n>2 else 0)
        print(' A_n small (paths added):',[(n,str(t[n])) for n in range(3,20)])
        for n in(100,300,1200): print(' n',n,'A_n/(K n^17)',float(t[n]/K/Q(n)**17))
