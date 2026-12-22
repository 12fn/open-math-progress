"""Independent recheck for Jeffs 1806.02014v3 Question 7.3.  Shares no code with the author.
Words and faces are int bitmasks.  A morphism is tested literally: EVERY trunk pulls back to a trunk.
2020 convention: the whole code is a trunk (an output neuron may be always present)."""
import sys, itertools as it
from collections import defaultdict

def bits(m):
    i=0
    while m:
        if m&1: yield i
        m>>=1; i+=1
def trunks(code, n):
    return {frozenset(c for c in code if s&c==s) for s in range(1<<n)}|{frozenset()}
def is_morphism(f, src_tr, dst_tr):
    return all(frozenset(x for x in f if f[x] in T) in src_tr for T in dst_tr)
def complexes(n):
    """all nonvoid complexes on ground set [n] whose vertices are exactly [n], up to relabelling"""
    full=range(1<<n); big=[s for s in full if bin(s).count('1')>=2]; seen=set(); out=[]
    def rec(i,cur):
        if i==len(big):
            fs=frozenset(cur)
            if fs in seen: return
            for p in it.permutations(range(n)):
                seen.add(frozenset(sum(1<<p[b] for b in bits(s)) for s in fs))
            out.append(fs); return
        rec(i+1,cur)
        s=big[i]
        if all(s&~(1<<b) in cur for b in bits(s)): rec(i+1,cur|{s})
    big.sort(key=lambda s:(bin(s).count('1'),s))
    rec(0,frozenset([0]+[1<<i for i in range(n)]))
    return out
def presentations(X, n, m):
    """all maps X -> 2^[m] given by m trunks; test None = never, 0 = always"""
    tests=[None]+sorted(X)
    for ts in it.product(tests,repeat=m):
        yield ts,{x:sum(1<<j for j,t in enumerate(ts) if t is not None and t&x==t) for x in X}

# ---------- 1. two lifts on the chain, all complexes up to 5 vertices for the full simplex, 4 otherwise
def chain_check(N):
    cnt=0; allcnt=0
    for n in range(0,N+1):
        for X in complexes(n):
            tr=trunks(X,n)
            for (A,B),f in presentations(X,n,2) if n else [((None,None),{0:0})]:
                if set(f.values())!={0,1,3}: continue
                assert A not in (None,0) and A&B==A and A!=B
                for j in bits(B&~A):
                    h={x:(x if A&x==A else x&~(1<<j)) for x in X}
                    assert all(h[x] in X for x in X) and is_morphism(h,tr,tr)
                    assert all(f[h[x]]==f[x] for x in X) and h[1<<j]==0
                    allcnt+=1
                cnt+=1
    print('chain: presentations',cnt,'(two lifts found for every j in B\\A:',allcnt,'cases)')

# ---------- 2. classification
def iso(f,tr,ctr):
    if len(set(f.values()))!=len(f): return False
    inv={v:k for k,v in f.items()}
    return is_morphism(inv,ctr,tr)
def classification(N,m):
    tot=isos=0
    for n in range(0,N+1):
        for X in complexes(n):
            tr=trunks(X,n)
            cone=sorted(set(X)|{x|1<<n for x in X}); ctr=trunks(cone,n+1)
            for ts,f in presentations(X,n,m):
                C=frozenset(f.values()); Ct=trunks(C,m); assert is_morphism(f,tr,Ct)
                bad=[v for v in range(n) if f[1<<v]==f[0]]
                I=iso(f,tr,Ct); assert I==(not bad); tot+=1; isos+=I
                for v in bad:
                    h0={x:(x&~(1<<n) if x>>n else 0) for x in cone}
                    h1={x:(x&~(1<<n) if x>>n else x&(1<<v)) for x in cone}
                    assert h0!=h1 and is_morphism(h0,ctr,tr) and is_morphism(h1,ctr,tr)
                    assert set(h0.values())==set(h1.values())==set(X)
                    assert all(f[h0[x]]==f[h1[x]] for x in cone)
    print(f'classification: {tot} presentations from complexes with <= {N} vertices, {m} output neurons; {isos} isomorphisms')

# ---------- 3/4. existence only
def patterns(C):
    C=sorted(C); down={c:frozenset(x for x in C if x&c==x) for c in C}; ideals=set(down.values()); P=[]
    for r in range(1<<len(C)):
        p=frozenset(C[i] for i in bits(r))
        if all(down[c]-p in ideals for c in C): P.append(p)
    return P
def build(C,Q):
    """K_Q and F_Q for a list Q of patterns"""
    E={x:sum(1<<i for i,p in enumerate(Q) if x in p) for x in C}; K={}
    for S in range(1<<len(Q)):
        D=[x for x in C if E[x]&S==E[x]]
        if any(all(x&c==x for x in D) for c in C):
            top=[c for c in D if all(x&c==x for x in D)]; assert len(top)==1; K[S]=top[0]
    assert all(K.get(E[x])==x for x in C)
    return E,K
def smallest(C):
    P=patterns(C)
    J=[p for p in P if p and not any(a<p and b<p and a|b==p for a in P for b in P)]
    EJ,KJ=build(C,J)
    up=lambda S: all(J[i]<=J[k] and S>>k&1 or not J[i]<=J[k] for i in bits(S) for k in range(len(J)))
    uf=[S for S in KJ if up(S)]
    L={S:KJ[S] for S in KJ if any(S&U==S for U in uf)}
    return P,J,EJ,L
def least(b,C): # least face over each word
    out={}
    for x in C:
        T=[t for t in b if b[t]&x==x]; m=T[0]
        for t in T: m&=t
        assert m in b and b[m]&x==x; out[x]=m
    return out
def lifts_through(src,Asrc,b,B,n):
    """is there u: src -> B, b u = src?  For each vertex the largest allowed test is optimal."""
    T=[]
    for v in range(n):
        xs=[x for x in B if B[x]>>v&1]
        if not xs: T.append(None); continue
        m=-1
        for x in xs: m&=Asrc[x]
        T.append(m)
    for S in src:
        u=sum(1<<v for v,t in enumerate(T) if t is not None and t&S==t)
        if u not in b or b[u]!=src[S]: return False
    return True
def brute_lift(src,b,n):
    F=sorted(src)
    for ts in it.product([None]+F,repeat=n):
        if all((u:=sum(1<<v for v,t in enumerate(ts) if t is not None and t&S==t)) in b and b[u]==src[S] for S in F): return True
    return False
def over_iso(b,n,L,k):
    if n!=k or len(b)!=len(L): return False
    return any(all(b.get(sum(1<<p[i] for i in bits(S)))==L[S] for S in L) for p in it.permutations(range(n)))
def existence(N,m):
    cache={}; npres=nweak=neq=nbrute=0; maxP=0; skipped=set()
    for n in range(0,N+1):
        for X in complexes(n):
            for ts,g in presentations(X,n,m):
                C=frozenset(g.values())
                if C not in cache:
                    assert all(a&b in C for a in C for b in C)
                    P,J,EJ,L=smallest(C); maxP=max(maxP,len(P))
                    if len(P)<=12:
                        E,K=build(C,P); K2=(P,E,K)
                    else: K2=None; skipped.add(C)
                    used={i for S in L for i in bits(S)}
                    assert used==set(range(len(J)))
                    cache[C]=(L,least(L,C),len(J),K2)
                L,AL,k,K2=cache[C]; A=least(g,C); npres+=1
                # every presentation lifts through F_L and through the full K of section 3
                assert lifts_through(g,A,L,AL,k)
                if K2:
                    P,E,K=K2
                    need=[sum(1<<i for i in range(n) if frozenset(x for x in C if A[x]>>i&1)==p) for p in P]
                    pats={frozenset(x for x in C if A[x]>>i&1) for i in range(n)}
                    assert pats<=set(P)
                    for t in g:
                        H=sum(1<<q for q,r in enumerate(need) if r&t==r)
                        assert K.get(H)==g[t]
                # weakly terminal iff F_L lifts through g
                w=lifts_through(L,AL,g,A,n)
                if len(L)<=9 and n<=2 or (len(L)<=5 and n<=3):
                    assert w==brute_lift(L,g,n); nbrute+=1
                if w:
                    nweak+=1; assert len(g)>=len(L)
                    if len(g)==len(L): assert over_iso(g,n,L,k); neq+=1
                    # vertex injection of L as a subcomplex
                    assert any(all(sum(1<<p[i] for i in bits(S)) in g for S in L) for p in it.permutations(range(n),k))
    print(f'existence: {npres} presentations (<= {N} vertices, {m} outputs) onto {len(cache)} codes, all lift through F_L'
          f' and through K (|P| up to {maxP}, {len(skipped)} codes too big for full K);')
    print(f'  {nweak} are weakly terminal, all contain L, {neq} have equal face count and are isomorphic to F_L over C; {nbrute} decisions cross-checked by brute force')
if __name__=="__main__":
    chain_check(4); classification(3,3); classification(4,2); existence(3,3); existence(4,2); existence(4,3)
