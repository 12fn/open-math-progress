# Referee: generic partizan canonical-form engine; heaps built from the RULES only.
# Position set of m-part splits handled by DP over canonical forms (value of a sum = canonical form of the sum).
import sys
sys.setrecursionlimit(100000)
G={}; L=[]; R=[]           # interned canonical games: id -> (left ids, right ids)
le_m={}; add_m={}
def raw(l,r):
    k=(l,r)
    if k not in G: G[k]=len(L); L.append(l); R.append(r)
    return G[k]
def le(a,b):               # a<=b : no Left option of a >= b, no Right option of b <= a
    if a==b: return True
    k=(a,b); v=le_m.get(k)
    if v is None:
        v=not any(le(b,x) for x in L[a]) and not any(le(y,a) for y in R[b])
        le_m[k]=v
    return v
def add(a,b):
    if a>b:a,b=b,a
    k=(a,b); v=add_m.get(k)
    if v is None:
        v=canon({add(x,b) for x in L[a]}|{add(a,x) for x in L[b]},{add(x,b) for x in R[a]}|{add(a,x) for x in R[b]})
        add_m[k]=v
    return v
Z=raw((),())
# correct reversibility tests: Left option a reversible through ar iff ar <= G ; Right option a through al iff al >= G
def canon(l,r):
    l=set(l); r=set(r)
    def G_ge(b): return not any(le(y,b) for y in r) and not any(G_le(x) for x in L[b])
    # G_le(b): G<=b ; G_ge(b): b<=G
    def G_le(b): return not any(le(b,x) for x in l) and not any(G_ge(y) for y in R[b])
    while True:
        l={a for a in l if not any(b!=a and le(a,b) for b in l)}
        r={a for a in r if not any(b!=a and le(b,a) for b in r)}
        ch=False
        for a in sorted(l):
            for ar in R[a]:
                if G_ge(ar): l.discard(a); l|=set(L[ar]); ch=True; break
            if ch: break
        if ch: continue
        for a in sorted(r):
            for al in L[a]:
                if G_le(al): r.discard(a); r|=set(R[al]); ch=True; break
            if ch: break
        if not ch: return raw(tuple(sorted(l)),tuple(sorted(r)))
STAR=canon({Z},{Z}); UP=canon({Z},{STAR}); DOWN=canon({STAR},{Z})
assert add(STAR,STAR)==Z and add(UP,DOWN)==Z and le(Z,UP) and not le(UP,Z) and not le(UP,STAR) and not le(STAR,UP)
one=canon({Z},()); assert canon({Z},{one})!=Z and add(canon({Z},{one}),canon({Z},{one}))==one   # 1/2+1/2=1
mD=[Z]
def md(q):
    while len(mD)<=q: mD.append(add(mD[-1],DOWN))
    return mD[q]
def heaps(Lc,Rc,nmax):
    """canonical values C[1..nmax] for PB(Lc|Rc); V[m][s]= set of values of splits of s into m nonempty heaps"""
    mx=max(Lc|Rc)+1; C=[None]*(nmax+1); V=[[set() for _ in range(nmax+1)] for _ in range(mx+1)]
    for n in range(1,nmax+1):
        for m in range(2,min(mx,n)+1):
            s=set()
            for i in range(1,n):
                if n-i>=m-1:
                    for v in V[m-1][n-i]: s.add(add(v,C[i]))
            V[m][n]=s
        l=set();r=set()
        for c in Lc:
            if c+1<=n: l|=V[c+1][n]
        for c in Rc:
            if c+1<=n: r|=V[c+1][n]
        C[n]=canon(l,r); V[1][n]={C[n]}
    return C
def claimed(n,d):
    v=md((n-1)//d); return add(v,STAR) if n%2==0 else v
if __name__=="__main__":
    tot=0;bad=0
    for k,nmax,extras in [(1,60,[(),(3,),(2,5),(3,4,7),tuple(range(3,12))]),(2,90,[(),(5,),(4,6),(5,7,9),tuple(range(5,14))]),
                   (3,90,[(),(7,),(8,),(7,9,12)]),(4,100,[(),(9,),(11,13)]),(5,100,[(),(11,),(12,15)]),(7,100,[(),(15,17)])]:
        d=2*k
        for e in extras:
            C=heaps({1},{1,d}|set(e),nmax)
            b=[n for n in range(1,nmax+1) if C[n]!=claimed(n,d)]
            tot+=nmax;bad+=len(b); print("k",k,"extra",e,"n<=",nmax,"mismatches",b[:5],flush=True)
    print("total heaps",tot,"mismatches",bad)
    # controls: hypotheses really used
    for name,lc,rc in [("odd first cut {1|1,3}",{1},{1,3}),("odd {1|1,5}",{1},{1,5}),("no 1-cut {1|2}",{1},{2}),("extra smaller cut {1|1,3,4}",{1},{1,3,4}),("extra Left cut {1,2|1,4}",{1,2},{1,4})]:
        try:
            C=heaps(lc,rc,14); d=max(2,min(rc-{1})); d+=d%2
            print("control",name,"first mismatch with formula d=%d:"%d,next((n for n in range(1,15) if C[n]!=claimed(n,d)),None))
        except RecursionError: print("control",name,"recursion")
