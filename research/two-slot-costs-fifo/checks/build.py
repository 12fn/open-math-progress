"""Untrusted certificate generator. Page labels 0,1,2. Action 2 is free."""
import json
from itertools import permutations, product

def potentials(n, arcs):
    h=[[0,0] for _ in range(n)]
    for _ in range(n+1):
        changed=False
        for x,y,b in arcs:
            for k in (0,1):
                if h[x][k]<h[y][k]+b[k]:
                    h[x][k]=h[y][k]+b[k]
                    changed=True
        if not changed:return h
    raise ValueError('positive cycle')

# For each column, scaled online charges and scaled comparator charges.
small=(([12,12,0],[24,24,0]),([12,20,0],[24,40,0]))
mid=(small[1],([12,36,0],[36,108,0]))
late=(mid[1],([0,12,0],[9,0,0])) # heavy comparator move forbidden
fifo=(small[1],([0,12,0],[9,39,0]))
five=(mid[1],([0,12,0],[8,60,0]))

def score(cols,a,d):
    return [on[a]-off[d] for on,off in cols]

S=list(permutations(range(3),2))
def lower(cols,weight,cap):
    start=(0,)*6
    rows=[start]
    arcs=[]
    destinations=[]
    for n,p in enumerate(rows):
        dest=[]
        for a in (0,1):
            M=[(9999,)]*6
            for i,(u,v) in enumerate(S):
                if p[i] is None:continue
                for d in ([2] if 2 in (u,v) else [0,1]):
                    t=[u,v,2]
                    t[d]=2
                    j=S.index(tuple({2:a,a:2}.get(x,x) for x in t[:2]))
                    M[j]=min(M[j],(p[i]+[1,weight,0][d],(1 if weight==1 else -1)*int(d==1),i,d))
            base=min(M)[0]
            q=tuple(z[0]-base if z[0]-base<=cap else None for z in M)
            if q not in rows: rows.append(q)
            dest.append(rows.index(q))
            for j,z in enumerate(M):
                if q[j] is not None:
                    _,_,i,d=z
                    arcs.append((6*n+i,6*dest[-1]+j,[-v for v in score(cols,a,d)]))
        destinations.append(dest)
    h=potentials(6*len(rows),arcs)
    D=[{i:h[6*n+i] for i,z in enumerate(p) if z is not None} for n,p in enumerate(rows)]
    def better(m,n):
        return all(i in D[n] and all(x<=y for x,y in zip(v,D[n][i])) for i,v in D[m].items())
    keep=[m for m in range(len(D)) if not any(better(n,m) and (n<m or not better(m,n)) for n in range(len(D)))]
    def rep(i):return next(r for r,m in enumerate(keep) if better(m,i))
    live=[rep(0)]
    for n in live:
        for i in destinations[keep[n]]:
            if rep(i) not in live: live.append(rep(i))
    return [[[[*S[i],*v] for i,v in D[keep[n]].items()],*[live.index(rep(i)) for i in destinations[keep[n]]]] for n in live]

def pinned(word,cols,q):
    # Pin the expensive offline page.
    L=[]
    G=[]
    while (q,len(L)%len(word)) not in L:
        a=word[len(L)%len(word)]
        L.append((q,len(L)%len(word)))
        d=2 if 2 in q else 0
        t=(2,q[1]) if d==0 else q
        q=tuple({2:a,a:2}.get(x,x) for x in t)
        G.append([-v for v in score(cols,a,d)])
    assert L.index((q,len(L)%len(word)))==0
    h=potentials(len(L),[(i,(i+1)%len(L),v) for i,v in enumerate(G)])
    return [[[[*q,*h[i]]],(i+1)%len(L) if word[a]==0 else -1,(i+1)%len(L) if word[a]==1 else -1] for i,(q,a) in enumerate(L)]

U=[p for p in product(range(3),repeat=2) if p[0]==2 or p[0]!=p[1]]
def upper(cols,word):
    arcs=[]
    for i,a in enumerate(word):
        for j,p in enumerate(U):
            for x in range(3):
                b=x if x!=2 else a
                for k in (0,1):
                    t=[2 if x==2 and y==a else y for y in p]
                    t[k]=b
                    def add(d):
                        arcs.append((7*i+j,7*((i+(x==2))%len(word))+U.index(tuple(t)),score(cols,a if x==2 else 2,d)))
                    if p[k]==x:add(2)
                    if x==2 or x not in p:add(k)
    h=potentials(7*len(word),arcs)
    return [[[*p,*h[7*i+j]] for j,p in enumerate(U)] for i in range(len(word))]

if __name__=='__main__':
    cert=[lower(small,1,1),lower(mid,3,2),pinned([0,1],late,(0,1)),upper(small,[0,1]),upper(fifo,[0,1]),upper(five,[0,0,1,0,1]),pinned([0,0,1,0,1],five,(1,2))]
    for t in cert:print(len(t),t[0])
    with open('certificate.json','w') as f:
        f.write('[\n'+',\n'.join('[\n'+',\n'.join(map(json.dumps,t))+'\n]' for t in cert)+'\n]\n')
