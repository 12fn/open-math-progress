"""Second reading of all-minimisers.md (Theorem E). Shares no code with the referee's programs.
Part 1: every plane (simple matroid of rank 3) on 4 to 8 points, as a family of long lines; which have small S_5 or S_6.
Part 2: delta of the six planes, by listing every one-point extension from the definition.
Part 3: the claimed minimisers built as sums, circuits counted, ranks 3 to 15.
Part 4: exhaustive search in ranks 3, 4 and 5: every simple matroid of rank n on m points with at most conj(n,m) circuits.
usage: all_minimisers.py [M]   (largest number of points in rank 5, 11 to 14, default 12)"""
import sys
if not __debug__: sys.exit('refusing to run under -O: the checks are asserts')
from math import comb
from itertools import combinations
from collections import Counter
if len(sys.argv)>2 or (len(sys.argv)==2 and sys.argv[1] not in ('11','12','13','14')): sys.exit('usage: all_minimisers.py [11|12|13|14]')
TOP=int(sys.argv[1]) if len(sys.argv)==2 else 12
S=lambda q,c,m,r: c-comb(q,2)*m+comb(q+1,3)*r
T=lambda q: comb(q,3)-q+2
def conj(n,m):
    """deal the vectors out one at a time, as in the 1998 text"""
    if m==n: return 0
    t=n//2; k=[2]*t
    for i in range(m-n-n%2): k[i%t]+=1
    return sum(comb(x,3) for x in k)+(1+comb(k[-1]-1,2) if n%2 else 0)

# ---- Part 1
def plane_circuits(v,lines):
    col={frozenset(t) for l in lines for t in combinations(l,3)}
    return len(col)+sum(1 for f in combinations(range(v),4) if not any(frozenset(t) in col for t in combinations(f,3)))
def all_planes(v):
    """families of point sets of size 3..v-1, any two sharing at most one point, one per isomorphism class (colour key, then search)"""
    cand=[frozenset(l) for k in range(v-1,2,-1) for l in combinations(range(v),k)]
    level={(): [()]}; out=[]; cur=[()]; out=[()]
    while cur:
        nxt=[]; seen={}
        for L in cur:
            for l in cand:
                if L and len(l)>len(L[-1]): continue
                if any(len(l&k)>1 for k in L): continue
                N=L+(l,)
                deg=[tuple(sorted(len(k) for k in N if x in k)) for x in range(v)]
                key=(tuple(sorted(map(len,N))),tuple(sorted(deg)),tuple(sorted(tuple(sorted(deg[x] for x in k)) for k in N)))
                if any(same(v,N,deg,A,da) for A,da in seen.get(key,[])): continue
                seen.setdefault(key,[]).append((N,deg)); nxt.append(N)
        out+=nxt; cur=nxt
    return out
def same(v,A,da,B,db):
    Bs=set(B); pa={frozenset(p):len(l) for l in A for p in combinations(l,2)}; pb={frozenset(p):len(l) for l in B for p in combinations(l,2)}
    def go(i,f):
        if i==v: return all(frozenset(f[x] for x in l) in Bs for l in A)
        return any(j not in f and da[i]==db[j] and all(pa.get(frozenset((h,i)))==pb.get(frozenset((f[h],j))) for h in range(i)) and go(i+1,f+[j]) for j in range(v))
    return go(0,[])
fano=[(0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,6),(2,3,6),(2,4,5)]
planes={'F7':(7,fano),'F7-':(7,fano[1:]),'K4':(6,[(0,1,2),(0,3,4),(1,3,5),(2,4,5)]),'A':(7,[(0,1,2,3),(0,4,5,6)]),
        'B':(7,[(0,1,2,3),(0,4,5),(1,4,6),(2,5,6)]),'P7':(7,[(0,1,2,3,4),(0,5,6)]),'P8':(8,[(0,1,2,3,4,5),(0,6,7)])}
planes={k:(v,[frozenset(l) for l in L]) for k,(v,L) in planes.items()}
sig=lambda v,L:(v,tuple(sorted(map(len,L))),plane_circuits(v,L))
count=[]; low5=Counter(); low6=Counter()
for v in range(4,9):
    PL=all_planes(v); count.append(len(PL))
    for L in PL:
        c=plane_circuits(v,L)
        if S(5,c,v,3)<=7: low5[sig(v,L)]+=1
        if S(6,c,v,3)<=16: low6[sig(v,L)]+=1
assert count==[2,4,9,23,68],count          # known numbers of simple matroids of rank 3
assert low5==Counter(sig(*planes[k]) for k in ('F7','F7-','K4','A','B','P7')),low5
assert low6==Counter(sig(*planes[k]) for k in ('F7','P8')),low6
f=lambda v: comb(v-1,3)-v+4
assert all(S(5,f(v),v,3)>7 and S(6,f(v),v,3)>16 for v in range(9,400))
assert [k for k in range(2,60) if S(5,comb(k,3),k,2)<=3]==[5,6] and [k for k in range(2,60) if S(6,comb(k,3),k,2)<=2]==[6,7]
print('planes on 4..8 points:',count,'; S_5 <= 7: six planes; S_6 <= 16: two planes')

# ---- Part 2
def delta(v,L):
    """fewest circuits through y over all extensions P+y inside the plane, y not a loop"""
    full=[set(l) for l in L]; cov={frozenset(p) for l in L for p in combinations(l,2)}
    full+=[set(p) for p in combinations(range(v),2) if frozenset(p) not in cov]
    def through(rk):       # circuits containing y=v, from the rank function
        n=0
        for k in range(1,4):
            for A in combinations(range(v),k):
                X=A+(v,)
                if rk(X)==k and all(rk(X[:i]+X[i+1:])==k for i in range(k+1)): n+=1
        return n
    def rank(X,lines,par=None):
        X={par if (x==v and par is not None) else x for x in X}
        return len(X) if len(X)<3 else 2 if any(X<=l for l in lines) else 3
    par=min(through(lambda X,p=p:rank(X,full,p)) for p in range(v)); best=10**9
    def rec(i,on):          # y lies on a set of pairwise disjoint lines (else it is parallel to a point)
        nonlocal best
        if i==len(full):
            ls=[l|{v} if j in on else l for j,l in enumerate(full)]
            best=min(best,through(lambda X:rank(X,ls))); return
        rec(i+1,on)
        if not any(full[i]&full[j] for j in on): rec(i+1,on|{i})
    rec(0,frozenset()); return min(par,best)
D={k:delta(*planes[k]) for k in planes}; print('delta:',D)
assert D=={'F7':8,'F7-':9,'K4':5,'A':7,'B':9,'P7':8,'P8':12}      # exact values
claimed={'F7-':7,'K4':5,'A':7,'B':7,'P7':8,'P8':12}                # the text uses only these lower bounds, and 8 for F7
assert all(D[k]>=claimed[k] for k in claimed); D.update(claimed)   # go on with the weaker numbers of the text
for k in ('F7-','K4','A','B','P7'): assert S(5,plane_circuits(*planes[k]),planes[k][0],3)==7 and D[k]-4>0 and D[k]-1>3
assert S(5,14,7,3)==4 and S(6,14,7,3)==14 and S(6,31,8,3)==16 and D['F7']-4>3 and D['F7']-5>2 and D['F7']-1>3 and D['P8']-5>0

# ---- Part 3
def predicted(n,m):
    """Theorem E: (all minimisers among simple matroids, all minimisers without F7-minor), each as {Q: line sizes}, and the two minima"""
    t=n//2
    def fill(Q,k):          # t-1 lines of k or k+1 points beside Q, or None
        r=m-planes[Q][0]-k*(t-1); return tuple([k]*(t-1-r)+[k+1]*r) if 0<=r<=t-1 else None
    if 2*n<=m and 2*m<=5*n-3: A={'K4':fill('K4',4)}; return A,A
    if 5*n-1<=2*m and m<=3*n-2: return {'F7':fill('F7',5)},{q:fill(q,5) for q in ('P7','A','B','F7-','K4') if fill(q,5) is not None}
    q,j=divmod(m-2,t); C={f'P{q+2}':tuple([q]*(t-1-j)+[q+1]*j)}
    planes.setdefault(f'P{q+2}',(q+2,[frozenset(range(q)),frozenset((0,q,q+1))]))
    return ({'F7':fill('F7',6)},C) if 2*m<=7*n-7 else (C,C)
for n in range(3,16,2):
    for m in range(2*n,5*n):
        a,b=predicted(n,m); val=[{plane_circuits(*planes[Q])+sum(comb(k,3) for k in ks) for Q,ks in X.items()} for X in (a,b)]
        assert all(None not in X.values() for X in (a,b)) and len(val[0])==len(val[1])==1
        e=conj(n,m); x=2*n<=m and 2*m<=5*n-3; y=1 if x else 3 if 5*n-1<=2*m and m<=3*n-2 else 2 if m>=3*n-1 and 2*m<=7*n-7 else 0
        assert val==[{e-y},{e-x}],(n,m,val,e)
        assert len(b)==(1 if not(5*n-1<=2*m and m<=3*n-2) else 5 if m<=3*n-3 else 4)
print('claimed minimisers have the claimed numbers of circuits, n = 3, 5, ..., 15 and 2n <= m < 5n')

# ---- Part 4: matroids as (rank, points, set of circuits as bit masks)
pc=int.bit_count
def rank_table(m,C):
    dep=bytearray(1<<m); rk=bytearray(1<<m)
    for c in C: dep[c]=1
    for A in range(1,1<<m):
        sub=[A&~(1<<i) for i in range(m) if A>>i&1]
        if dep[A] or any(dep[s] for s in sub): dep[A]=1; rk[A]=max(rk[s] for s in sub)
        else: rk[A]=len(sub)
    return rk
def extensions(n,m,C):
    """circuit sets of all simple one-point extensions of the same rank: choose the set X of hyperplanes through the new point so that
    every flat of rank n-2 lies in 0, 1 or all of its hyperplanes from X; the new point is in the closure of A iff all hyperplanes containing A are in X"""
    rk=rank_table(m,C); full=(1<<m)-1
    flat=lambda r:[A for A in range(1<<m) if rk[A]==r and all(A>>i&1 or rk[A|1<<i]>r for i in range(m))]
    H=flat(n-1); G=[[i for i,h in enumerate(H) if g&h==g] for g in flat(n-2)]
    # subsets of each hyperplane, as a bitset over all 2^m point sets; one bitset per point for "does not contain the point"
    size=1<<m; no=[]
    for i in range(m):
        w=(1<<(1<<i))-1; p=2<<i
        while p<size: w|=w<<p; p*=2
        no.append(w)
    sub=[]
    for h in H:
        w=(1<<size)-1
        for i in range(m):
            if not h>>i&1: w&=no[i]
        sub.append(w)
    at=[[] for _ in H]
    for g,hs in enumerate(G):
        for h in hs: at[h].append(g)
    st=[None]*len(H); out=[]
    def put(h,val,trail):
        todo=[(h,val)]
        while todo:
            h,val=todo.pop()
            if st[h] is not None:
                if st[h]!=val: return False
                continue
            st[h]=val; trail.append(h)
            for g in at[h]:
                hs=G[g]; a=sum(1 for x in hs if st[x] is True); b=sum(1 for x in hs if st[x] is False)
                if a>=2 and b: return False
                if a>=2: todo+=[(x,True) for x in hs if st[x] is None]
                elif a==1 and b: todo+=[(x,False) for x in hs if st[x] is None]
        return True
    def rec(i):
        while i<len(H) and st[i] is not None: i+=1
        if i==len(H):
            ind=0
            for h,s in enumerate(st):
                if not s: ind|=sub[h]
            if not all(ind>>(1<<x)&1 for x in range(m)): return      # new point a loop or parallel to x
            new=((1<<size)-1)&~ind
            for x in range(m): new&=no[x]|((ind&no[x])<<(1<<x))
            out.append(new); return
        for val in (True,False):
            tr=[]
            if put(i,val,tr): rec(i+1)
            for h in tr: st[h]=None
    rec(0); return out
def colours(m,C):
    col=[0]*m
    for _ in range(3):
        cs=[(pc(c),tuple(sorted(col[i] for i in range(m) if c>>i&1))) for c in C]
        new=[(col[i],tuple(sorted(s for c,s in zip(C,cs) if c>>i&1))) for i in range(m)]
        names={x:k for k,x in enumerate(sorted(set(new)))}; key=tuple(sorted(new)); col=[names[x] for x in new]
    return col,hash(key)
def isomorphic(m,A,ca,B,cb):
    Bs=set(B); by=[[c for c in A if c.bit_length()==i+1] for i in range(m)]
    def go(i,f):
        if i==m: return True
        for j in range(m):
            if j not in f and ca[i]==cb[j]:
                g=f+[j]
                if all(sum(1<<g[x] for x in range(i+1) if c>>x&1) in Bs for c in by[i]) and go(i+1,g): return True
        return False
    return len(A)==len(B) and go(0,[])
def name(m,C):
    comp=list(range(m))
    for c in C:
        e=[i for i in range(m) if c>>i&1]; s={comp[i] for i in e}; comp=[min(s) if x in s else x for x in comp]
    rk=rank_table(m,C); out=[]
    for x in sorted(set(comp)):
        E=[i for i in range(m) if comp[i]==x]; mask=sum(1<<i for i in E); r=rk[mask]
        lines={sum(1<<z for z in E if rk[1<<a|1<<b|1<<z]==2) for a,b in combinations(E,2)}
        out.append((r,len(E),tuple(sorted(pc(l) for l in lines if pc(l)>2)) if r==3 else (),sum(1 for c in C if c&mask)))
    return tuple(sorted(out))
nmax=5; top={3:TOP-2,4:TOP-1,5:TOP}; bound={}
for n in range(nmax,2,-1):
    for m in range(top[n],n,-1):
        bound[n,m]=max(conj(n,m),bound.get((n,m+1),0)*(m-2)//(m+1),bound.get((n+1,m+1),0))      # M+1 -> M loses at least the share 3/(m+1)
prev={m:[tuple(sum(1<<i for i in t) for t in combinations(range(m),3))] for m in range(2,TOP)}   # rank 2: one line
for n in range(3,nmax+1):
    here={n:[()]}
    for m in range(n+1,top[n]+1):
        u=bound[n,m]; found=[]; ix={}
        def add(C):
            C=tuple(sorted(C)); col,h=colours(m,C)
            if any(isomorphic(m,C,col,A,a) for A,a in ix.get(h,[])): return
            ix.setdefault(h,[]).append((C,col)); found.append(C)
        for C in here[m-1]:
            for new in extensions(n,m-1,C):
                if len(C)+pc(new)<=u:
                    N=list(C)
                    while new: b=new&-new; N.append((b.bit_length()-1)|1<<(m-1)); new^=b
                    add(N)
        for C in prev.get(m-1,[]):
            if len(C)<=u: add(C)
        here[m]=found; least=min(map(len,found)); e=conj(n,m)
        short=[name(m,C) for C in found if len(C)<=e]
        if n%2 and m>=2*n:
            a,b=predicted(n,m); line=lambda ks:[(2,k,(),comb(k,3)) for k in ks]
            tag=lambda X:sorted(tuple(sorted(line(ks)+[(3,planes[Q][0],tuple(sorted(map(len,planes[Q][1]))),plane_circuits(*planes[Q]))])) for Q,ks in X.items())
            assert sorted(name(m,C) for C in found if len(C)==least)==tag(a),(n,m)
            free=[C for C in found if not any(x[1]==7 and x[3]==14 for x in name(m,C))]; l2=min(map(len,free))
            assert sorted(name(m,C) for C in free if len(C)==l2)==tag(b),(n,m); extra=f'; without F7 {l2}, {len(b)} minimiser(s)'
        else: assert least==e,(n,m,least,e); extra=''
        print(f'rank {n}, {m} points: {len(found)} matroids with at most {u} circuits, least {least}, printed configuration {e}{extra}',flush=True)
    prev=here
print('ALL CHECKS PASSED')
