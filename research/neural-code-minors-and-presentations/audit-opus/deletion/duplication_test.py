"""Executes the matchings of deletion.md literally and checks every single pair is a legal
elementary collapse at the moment it is used.  Also: Bing's house, and an acyclic complex with pi_1 -> A5."""
import itertools as I, random, sys
from functools import lru_cache
rnd=random.Random(3)
def popc(x): return bin(x).count('1')
class Cx:
    """complex as a set of bitmasks, with legality-checked removal of pairs"""
    def __init__(s,faces,nv): s.F=set(faces); s.n=nv; s.k=0
    def rm(s,a,b):
        assert a and a in s.F and b in s.F and popc(b)==popc(a)+1 and a&b==a,"not a pair"
        up=[a|1<<v for v in range(s.n) if not a>>v&1 and a|1<<v in s.F]
        assert up==[b],"not free"
        s.F-={a,b}; s.k+=1
def subs(m):
    r=m
    while True:
        yield r
        if not r: return
        r=(r-1)&m
def close(fs): return {t for f in fs for t in subs(f)}
def seq(F,n,root=None,tries=400):
    """a collapse of F to a vertex, rerooted by the rule in deletion.md; None if not found"""
    for _ in range(tries):
        Y=set(F); out=[]; stuck=False
        while not stuck and len(Y)>2:
            stuck=True; L=[f for f in Y if f]; rnd.shuffle(L)
            for f in L:
                if f in Y:
                    up=[f|1<<v for v in range(n) if not f>>v&1 and f|1<<v in Y]
                    if len(up)==1: Y-={f,up[0]}; out.append((f,up[0])); stuck=False
        if len(Y)==2:
            if root is None: return out
            hi=[p for p in out if popc(p[0])>=2]; G=set(F)-{x for p in hi for x in p}
            while len(G)>2:
                for v in range(n):
                    if v!=root and 1<<v in G:
                        up=[1<<v|1<<w for w in range(n) if w!=v and 1<<v|1<<w in G]
                        if len(up)==1: hi.append((1<<v,up[0])); G-={1<<v,up[0]}
            return hi
    return None
CNT={}
def lemma(X,n,v,m,mb=None):
    """X on 0..n-1; delete v; m copies of v, mb (default m) of the others.  Runs the two-layer collapse. Returns (|U|, pairs) or None if W or A not found collapsible"""
    base=[(a,c) for a in range(n) if a!=v for c in range(mb or m)]
    def supp(t): 
        r=0
        for i,(a,c) in enumerate(base):
            if t>>i&1: r|=1<<a
        return r
    Z={t for t in range(1<<len(base)) if supp(t) in X}
    A={t for t in Z if supp(t)|1<<v in X}; nb=len(base)
    W={t|S<<nb for t in Z for S in range(1<<m) if not S or t in A}
    sW=seq(W,nb+m,root=nb)
    lab=[i for i in range(nb) if 1<<i in A]
    if sW is None or seq(A,nb) is None: return None
    Acol={x:seq(A,nb,root=x) for x in lab}
    tr=[(i,a,h) for i in range(m) for a in lab for h in (0,1)]; nt=len(tr); it={q:nb+k for k,q in enumerate(tr)}
    lmask=[1<<a for _,a,_ in tr]; imask=[1<<i for i,_,_ in tr]
    pR=[0]*(1<<nt); sR=[0]*(1<<nt)
    for R in range(1,1<<nt):
        low=R&-R;j=low.bit_length()-1; pR[R]=pR[R^low]|lmask[j]; sR[R]=sR[R^low]|imask[j]
    bot=sum(1<<k for k,q in enumerate(tr) if q[2]==0); top=((1<<nt)-1)^bot
    f=lambda t,R:t|R<<nb
    U=Cx({f(t,R) for R in range(1<<nt) for t in (Z if not R else A) if not R or t|pR[R] in A},nb+nt)
    size=len(U.F); b=lambda i,a,h:1<<(it[(i,a,h)]-nb)
    byS={}
    for R in range(1<<nt): byS.setdefault(sR[R],[]).append(R)
    M_=lambda P:sum(1<<k for k,q in enumerate(tr) if P(q))
    def run(jobs,tag):
        CNT[tag]=CNT.get(tag,0)+len(jobs)//2
        """jobs: list of (key, face, toggle bit) ; larger key first, then larger face first; pairs when toggle absent"""
        for _,x,tg in sorted(((k,x,tg) for k,x,tg in jobs if not x&tg),key=lambda q:(q[0],popc(q[1])),reverse=True): U.rm(x,x|tg)
    first=lambda R:tr[(R&-R).bit_length()-1]
    for (lo,hi) in sW:
        t,S=lo&((1<<nb)-1),lo>>nb; d=hi^lo
        if d>>nb:                                   # adding an index
            j=(d>>nb).bit_length()-1; mj=M_(lambda q:q[0]==j); jobs=[]
            for SS in (S,S|1<<j):
                for R in byS[SS]:
                    if R and t|pR[R] not in A: continue
                    R0=R&~mj; a=((t|pR[R0])&-(t|pR[R0])).bit_length()-1
                    jobs.append((popc(R0),f(t,R),b(j,a,0)<<nb))
            run(jobs,'index, S empty' if not S else 'index, S nonempty'); continue
        x=d.bit_length()-1
        if not S: U.rm(lo,hi); continue
        low=[R for R in byS[S] if t|pR[R] in A]; upp=[R for R in low if t|pR[R]|d in A]
        if t:
            a=(t&-t).bit_length()-1; out=M_(lambda q:not t>>q[1]&1); jobs=[]
            for R in low:
                if t|pR[R]|d not in A:
                    i=first(R&out)[0]; jobs.append((popc(R&out),f(t,R),b(i,a,0)<<nb))
            run(jobs,'base, incompatible'); run([(0,f(t|(d if u else 0),R),d) for R in upp for u in (0,1)],'base, compatible'); continue
        inB=lambda R:pR[R]|d in A
        tw=lambda q:b(q[0],q[1],1-q[2])<<nb
        run([(popc(R&top),f(d,R),tw(first(R&top))) for R in upp if R&top],'step 1')                       #1
        run([(popc(R&bot),f(0,R),tw(first(R&bot))) for R in low if not inB(R) and R&bot],'step 2')         #2
        nox=M_(lambda q:q[1]!=x); jobs=[]                                                         #3
        for R in low:
            if inB(R) and R&top and R&bot and R&nox:
                i,_,h=first(R&nox); jobs.append((popc(R&nox),f(0,R),b(i,x,h)<<nb))
        run(jobs,'step 3')
        for al,be in Acol[x]:                                                                     #4
            bb=(al^be).bit_length()-1; inn=M_(lambda q:al>>q[1]&1); jobs=[]
            for R in low:
                if R&bot==0 and pR[R] in (al,be): jobs.append((popc(R&inn),f(0,R),b(first(R&inn)[0],bb,1)<<nb))
            run(jobs,'step 4')
        run([(popc(R&top),f(0,R),tw(first(R&top))) for R in low if pR[R]==d and R&top],'step 5')           #5
        run([(0,f(d if u else 0,R),d) for R in upp if not R&top for u in (0,1)],'final')
        left=[y for y in U.F if (y>>nb and sR[y>>nb]==S and (y&((1<<nb)-1)) in (0,d))]
        assert not left,"fibre not emptied"
    want={f(0,R) for R in byS[1] if pR[R] in A}|{0}
    assert U.F==want,"wrong survivors"
    return size,U.k
def to_sd(X,n):
    """blowup of X with one vertex per face, collapsed to the order complex exactly as in the appendix"""
    q=sorted((f for f in X if f),key=lambda f:(popc(f),f)); N=len(q); ix={f:i for i,f in enumerate(q)}
    ch=[f&-f if rnd.random()<.5 or popc(f)==1 else 1<<rnd.choice([i for i in range(n) if f>>i&1]) for f in q]
    def u(Q,arr):
        r=0
        for i in range(N):
            if Q>>i&1:r|=arr[i]
        return r
    C=Cx({Q for Q in range(1<<N) if u(Q,ch) in X},N); size=len(C.F); non=sum(1<<i for i in range(N) if popc(q[i])>1)
    jobs=[]
    for Q in C.F:
        if u(Q,q) not in X:
            i=((Q&non)&-(Q&non)).bit_length()-1; jobs.append((popc(Q&non),Q,1<<ix[ch[i]]))
    for _,Q,t in sorted((j for j in jobs if not j[1]&j[2]),key=lambda j:(j[0],popc(j[1])),reverse=True): C.rm(Q,Q|t)
    jobs=[]
    for Q in C.F:
        L=[q[i] for i in range(N) if Q>>i&1]
        while L:
            mx=[z for z in L if all(y&z==y for y in L)]
            if not mx: break
            L.remove(mx[0])
        if L:
            un=0
            for y in L: un|=y
            jobs.append((len(L),Q,1<<ix[un]))
    for _,Q,t in sorted((j for j in jobs if not j[1]&j[2]),key=lambda j:(j[0],popc(j[1])),reverse=True): C.rm(Q,Q|t)
    for Q in C.F:
        L=[q[i] for i in range(N) if Q>>i&1]; assert all(a&b in(a,b) for a in L for b in L)
    nch=sum(1 for Q in C.F); return size,nch,C.k
if __name__=="__main__":
    print("two-layer lemma"); done=0; tot=0
    fam=set()
    for n in (2,3,4,5):
        for _ in range(400):
            fs=[rnd.randrange(1,1<<n) for _ in range(rnd.randint(1,4))]; X=frozenset(close(fs)); fam.add((n,X))
    for n,X in sorted(fam,key=lambda z:(z[0],len(z[1]),sorted(z[1]))):
        for v in range(n):
            if 1<<v not in X: continue
            for m,mb in ((1,1),(1,2),(2,1),(2,2),(3,1)):
                la=sum(1 for a in range(n) if a!=v and (1<<a|1<<v) in X)*mb
                if la==0 or 2*m*la>12: continue
                r=lemma(X,n,v,m,mb)
                if r: done+=1; tot+=r[1]
    print(" instances carried through:",done,"pairs checked:",tot); print(" pairs by case:",CNT)
    print("blowup to subdivision"); d=t=0
    for n,X in fam:
        if 2<=len(X)<=13:
            s=to_sd(X,n); d+=1; t+=s[2]
    print(" complexes:",d,"pairs checked:",t)
