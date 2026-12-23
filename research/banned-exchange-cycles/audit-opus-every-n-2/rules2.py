"""Clause forms of the statements of section 8, tested from the definition with clause.cpp. usage: rules2.py CLAUSE_BINARY MAXN"""
import sys,itertools,subprocess,random
from tree import canon,ckey
B,N=sys.argv[1],int(sys.argv[2])
arcs=lambda c:{(c[k],c[(k+1)%len(c)]) for k in range(len(c))}
def cyc(A):
    su={}
    for a,b in sorted(A): su.setdefault(a,[]).append(b)
    out=[]
    def go(p):
        for y in su.get(p[-1],()):
            if y==p[0]: out.append(tuple(p))
            elif y>p[0] and y not in p: go(p+[y])
    for v in su: go([v])
    return out
def pairs(maxn,lmin=3):
    """all pairs of cycles up to names: L=0..k-1, D arbitrary, total at most maxn agents"""
    for k in range(2,maxn+1):
        L=tuple(range(k))
        for m in range(2,maxn+1):
            for s in range(max(0,m-(maxn-k)),min(k,m)+1):
                for S in itertools.combinations(range(k),s):
                    for p in itertools.permutations(S+tuple(range(k,k+m-s))):
                        c=canon(p)
                        if c==p and [x for x in p if x>=k]==sorted(x for x in p if x>=k): yield L,p
                        elif p[0]==min(p) and s==0: pass
T={}
def add(name,P,Q):
    P=[canon(p) for p in P];Q=sorted({canon(q) for q in Q})
    if any(p in Q for p in P): return
    k=ckey(P,Q); assert k; T.setdefault(k,set()).add(name)
sw=lambda C:[c for c in C if len(c)==2]
for L,D in pairs(N):
    if L==D: continue
    A,E=arcs(L),arcs(D); G=A|E; C=cyc(G)
    for p,q in A:
        if (q,p) in E and len(L)>2 and len(D)>2:
            for e in A-E: add('K',[L,D],[c for c in C if not arcs(c)&{e,(q,p)}]+[(p,q)])
            add('C23 h=p',[L,D],[(p,q)]+[c for c in C if p not in c]); add('C23 h=q',[L,D],[(p,q)]+[c for c in C if q not in c])
    if len(L)>2 and len(D)>2:
        if len(L)==3:   # Lemma 27: L=(v a z), D through v->z
            for r in range(3):
                v,a,z=L[r:]+L[:r]
                if (v,z) in E:
                    d=D[D.index(v):]+D[:D.index(v)]; S=sw(C)
                    if a not in d: add('L27 a not on D',[L,D],S)
                    else:
                        j=d.index(a); P=d[2:j];Q=d[j+1:]
                        if not P or not Q: add('L27 empty path',[L,D],S)
                        else: add('L27 zPa',[L,D],S+[(z,)+P+(a,)]); add('L27 aQv',[L,D],S+[(a,)+Q+(v,)])
        if len(L)==len(D) and set(L)==set(D) and arcs(L)=={(b,a) for a,b in E}: add('reverse',[L,D],sw(C))
def comp(tot,parts):
    if parts==1: yield (tot,);return
    for x in range(tot+1):
        for r in comp(tot-x,parts-1): yield (x,)+r
for tot in range(0,N-1):   # Lemma 26
    for l in comp(tot,3):
        it=iter(range(2,99)); Ps=[[next(it) for _ in range(x)] for x in l]
        if sorted(l)[:2]==[0,0]: continue
        c=lambda i,j:tuple([0]+Ps[i]+[1]+Ps[j][::-1])
        add('L26',[c(0,1),c(1,2)],sw(cyc(arcs(c(0,1))|arcs(c(1,2)))))
M=N+1
for s in range(2,M-1):     # Lemma 30: S=0..s-1, x=0,y=1,u=s,v=s+1; P,Q any paths in S
    for a in range(s-1):
        for P in itertools.permutations(range(2,s),a):
            for b in range(s-1):
                for Q in itertools.permutations(range(2,s),b):
                    if set(P)|set(Q)!=set(range(2,s)): continue
                    U=(s,1)+P+(0,);V=(s+1,0)+Q+(1,);C=cyc(arcs(U)|arcs(V)); add('L30',[U,V],[c for c in C if s not in c and s+1 not in c])
for t in range(4,M+2):     # Lemma 31: D=0..t-1 with k=t-1,i=0,a=1; b, x'; also the reading x=k without Q
    D=tuple(range(t)); k=t-1
    for b in range(2,k):
        for x1 in range(b,k):
            x=x1+1; P=(0,)+D[b:x1+1]; H=(0,)+D[b:]
            if x<k: add('L31',[D,P,D[x:]],[H])
            else: add('L31 x=k',[D,P],[H])
ks=list(T); fmt=lambda S:' ; '.join(' '.join(map(str,c)) for c in S)
r=subprocess.run([B],input=''.join(fmt(P)+' | '+fmt(Q)+'\n' for P,Q in ks),capture_output=True,text=True); o=r.stdout.split(); assert len(o)==len(ks)
import collections; cnt=collections.Counter(); bad=collections.defaultdict(list)
for k,v in zip(ks,o):
    for nme in T[k]: cnt[nme]+=1; v=='BAD' and bad[nme].append(k)
print(r.stderr.strip()); print(dict(cnt)); print('BAD',{a:(len(b),b[:3]) for a,b in bad.items()})
