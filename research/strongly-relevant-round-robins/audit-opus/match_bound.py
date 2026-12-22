# audit script
import random, math, sys
import numpy as np
def balance(n,edges):
    adj=[[] for _ in range(n+1)]; E=list(edges); deg=[0]*n
    for a,b in E: deg[a]+=1;deg[b]+=1
    E2=E+[(v,n) for v in range(n) if deg[v]%2]
    for k,(a,b) in enumerate(E2): adj[a].append((b,k));adj[b].append((a,k))
    used=[False]*len(E2); out=[]
    for s in range(n+1):
        while adj[s]:
            v=s
            while True:
                while adj[v] and used[adj[v][-1][1]]: adj[v].pop()
                if not adj[v]: break
                u,k=adj[v].pop(); used[k]=True
                if k<len(E): out.append((v,u))
                v=u
    assert len(out)==len(E); return out
def orders(n):
    A=[(i,j) for i in range(n) for j in range(i+1,n)]
    r=A[:];random.shuffle(r);yield 'random',r
    yield 'one player at a time',A
    yield 'reserved last',[(i,j) for j in range(n) for i in range(j)]
    z=list(range(n-1)); random.shuffle(z)
    B=[e for e in r if n-1 not in e];yield 'random, one player last',B+[(i,n-1) for i in z]
    N=n+n%2;ro=[];p=list(range(N))
    for _ in range(N-1):
        for i in range(N//2):
            a,b=sorted((p[i],p[N-1-i]))
            if b<n: ro.append((a,b))
        p=[p[0]]+[p[-1]]+p[1:-1]
    yield 'rounds',ro
from collections import Counter
def degs(n,order,t):
    d=[n-1]*n
    for a,b in order[:t]: d[a]-=1;d[b]-=1
    return d
def count(n,order,t,sc):
    # true count of bad matches from time t on, results after t chosen: a loses everything, others arbitrary
    pass
def matchbound(n,order):
    e=n*4//100; deg=[n-1]*n; t1=t2=None
    for t in range(len(order)+1):
        s=sorted(deg)[::-1]
        if t1 is None and 2*s[0]+s[1]<=n-5: t1=t
        if t2 is None and s[1]<=e: t2=t
        if t1 is not None and t2 is not None: break
        a,b=order[t];deg[a]-=1;deg[b]-=1
    if t1<=t2: case='A';t=t1
    else:
        case='B' if max(degs(n,order,t2))<=58*n//100 else 'C'; t=t2
    deg=degs(n,order,t)
    if case=='C':
        while max(deg)>58*n//100:
            x,y=order[t];deg[x]-=1;deg[y]-=1;t+=1
    ix=sorted(range(n),key=lambda i:-deg[i]);a,b=ix[0],ix[1];sc=[0]*n;mid=[]
    if case!='C':
        for x,y in order[:t]:
            if b in(x,y):sc[b]+=1
            elif a in(x,y):sc[x+y-a]+=1
            else:mid.append((x,y))
        for w,l in balance(n,mid):sc[w]+=1
        S=[]
    else:
        S=[];tot=0
        for x,y in order[t:]:
            if a in(x,y):
                S.append(x+y-a);tot+=deg[S[-1]]
                if 100*tot>=8*n:break
        Ss=set(S);gc={s:[] for s in S}
        for x,y in order[:t]:
            if a in(x,y):sc[x+y-a]+=1
            elif x in Ss and y in Ss:sc[x]+=1
            elif x in Ss or y in Ss:
                s,o=(x,y) if x in Ss else(y,x);gc[s].append(o)
            else:mid.append((x,y))
        for w,l in balance(n,mid):sc[w]+=1
        st=deg[a]+1
        for s in S:
            need=st-sc[s];assert 0<=need<=len(gc[s]);sc[s]+=need
            for o in gc[s][need:]:sc[o]+=1
            st+=1+deg[s]
    bad=0;iso=None
    lo=np.array(sc);hi=lo+np.array(deg)
    for x,y in order[t:]:
        f=lambda i:int(((lo<=hi[i])&(lo[i]<=hi)).sum())==1
        if f(x) or f(y):bad+=1
        if x==a:w,l=y,x
        elif y==a:w,l=x,y
        elif x==b and not S:w,l=x,y
        elif y==b and not S:w,l=y,x
        else:w,l=(x,y) if random.random()<.5 else(y,x)
        lo[w]+=1;hi[l]-=1
    assert bad>=.52*n-5,(case,bad,n)
    return case,bad
def more(n):
    yield from orders(n)
    A=[(i,j) for i in range(n-1) for j in range(i+1,n-1)]
    for f in (.3,.45,.5,.55,.58,.7):
        r=A[:];random.shuffle(r);o=list(range(n-1));random.shuffle(o);k=int(f*n)
        early=[(i,n-1) for i in o[k:]];late=[(i,n-1) for i in o[:k]]
        # leave ~6% regular residue among the leaves too, mixed with late centre games
        res=int(.06*n)*n//2
        pre=r[res:]+early;random.shuffle(pre);suf=r[:res]+late;random.shuffle(suf)
        yield 'part%s'%f,pre+suf
        yield 'cut%s'%f,(lambda z:(random.shuffle(z),z)[1])(r+early)+late
random.seed(11);C=Counter();worst=9
for n in (150,151,200,257,400,1000):
    for nm,o in more(n):
        assert len(set(o))==n*(n-1)//2
        c,b=matchbound(n,o);C[c]+=1;worst=min(worst,(b+5)/n)
        if n==1000:print(n,nm,c,b)
print(C,'min (bad+5)/n',round(worst,4))
