"""Referee's check of the finite facts behind the multiplication lemma, for GENERAL b.
Own code; reads nine.txt and join.txt only. usage: python3 lemma_check.py DATA_DIR"""
import sys
from itertools import product
from pathlib import Path
D=Path(sys.argv[1])
FIELD=["T01","2T0","12T","012","012"]
RING=[(-1,1,0),(2,-2,1),(0,2,-2),(1,0,2),(-1,1,0)]
def smooth(z):            # nonzero and only primes 2,3 => unit mod every b coprime to 6
    z=abs(z)
    if z==0:return False
    for p in (2,3):
        while z%p==0:z//=p
    return z==1
cross=[(l,r) for l in range(3) for r in range(3) if 1<=3+r-l<=3]
assert cross==[(l,r) for l in range(3) for r in range(l+1)]
# general-b slope facts
for t in range(5):
    for i in range(3):
        for j in range(i):
            assert FIELD[t][i]!=FIELD[t][j] and smooth(RING[t][i]-RING[t][j])
for c in range(4):
    for l,r in cross:
        if c<3: assert FIELD[c][l]!=FIELD[c+1][r]
        for sign in ((1,-1) if c==0 else (1,)):
            assert smooth(RING[c][l]-sign*RING[c+1][r]),(c,l,r,sign)
# tail automaton: every concatenation of blocks, preceded by triple 4, keeps lags<=3 separate
def sep(w,ok): return all(ok(w[i],w[j]) for i in range(len(w)) for j in range(i+1,min(i+4,len(w))))
for n in range(0,5):
    for bl in product((("T","0","1","2"),("T","-T","0","1","2")),repeat=n):
        assert sep(["0","1","2"]+[x for b in bl for x in b]+["T","0","1"],lambda a,b:a!=b)
    for bl in product(((2,-1,1,0),(2,-2,-1,1,0)),repeat=n+1):
        assert sep([-1,1,0]+[x for b in bl for x in b],lambda a,b:smooth(a-b))
print("slope facts hold for every b coprime to 6")
def perm(q):
    P=list(map(int,(D/("nine.txt" if q==9 else "join.txt")).read_text().split()))
    n=q*q; dg=2 if q==9 else 3
    dec=lambda z:tuple(z//3**i%3 for i in range(dg))
    enc=lambda t:sum(x*3**i for i,x in enumerate(t))
    def T(v): return ((-v[1])%3,v[0]) if q==9 else (v[2],(v[0]+v[2])%3,v[1])
    def H(s,k):
        u,v=dec(k%q),dec(k//q)
        w=T(v) if s=="T" else tuple(int(s)*x%3 for x in v)
        return enc(tuple((a+b)%3 for a,b in zip(u,w)))
    neg=[enc(tuple(-x%3 for x in dec(k%q)))+q*enc(tuple(-x%3 for x in dec(k//q))) for k in range(n)]
    orb=[0]
    while P[orb[-1]]!=0 and len(orb)<=n: orb.append(P[orb[-1]])
    assert len(orb)==n and set(orb)==set(range(n))
    a,d=orb[1],orb[2]; assert orb.index(neg[a])>2
    for l,r in cross: assert len({(H(str(l),k),H(str(r),P[k])) for k in range(n)})==n
    print(q,"P one cycle, 6 projections bijective, (a,d,-a)=",(a,d,neg[a]),"position of -a:",orb.index(neg[a]))
    return P,H,neg,a,d,n
def full(q,b,data):       # brute force: every cut, every crossing pair, all q^2 b^2 states, and the cycle
    P,H,neg,a,d,n=data
    h={s:[H(s,k) for k in range(n)] for s in "012T"}
    def A(k,x,y): return k,x,(-y%b if k in(a,d) else y)
    def B(k,x,y): return (neg[k] if x==0 else k),x,y
    def C(k,x,y): return k,((x+1)%b if k==0 else x),((y+1)%b if k==a else y)
    def DD(k,x,y): return P[neg[k] if x==0 else k],x,y
    st=[(k,x,y) for k in range(n) for x in range(b) for y in range(b)]
    for c,f in enumerate((A,B,C,DD)):
        assert len({f(*z) for z in st})==len(st)
        for l,r in cross:
            seen=set()
            for z in st:
                w=f(*z)
                seen.add((h[FIELD[c][l]][z[0]],(z[1]+RING[c][l]*z[2])%b,h[FIELD[c+1][r]][w[0]],(w[1]+RING[c+1][r]*w[2])%b))
            assert len(seen)==len(st),(c,l,r)
    z=(0,0,0);t=0
    while 1:
        z=DD(*C(*B(*A(*z))));t+=1
        if z==(0,0,0):break
    assert t==len(st)
    print(f"q={q} b={b}: 4 cuts x 6 crossing pairs bijective on all {t} states, one cycle")
for q in (9,27):
    data=perm(q)
    for b in ((1,5,7,11,25,35) if q==9 else (1,5,7)): full(q,b,data)
# order bookkeeping
got=set()
LIM=3_000_000
for b in range(1,LIM//243+1):
    if b%2 and b%3:
        for q in (9,27):
            n=27*q*b
            while n<=LIM: assert n not in got; got.add(n); n*=9
assert got=={n for n in range(1,LIM+1) if n%486==243}
print("iteration reaches exactly 243 mod 486 up to",LIM)
