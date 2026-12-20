import sys, itertools
from collections import Counter
def load(p):
    rows=[l.strip() for l in open(p) if l.strip()]
    D=[tuple(int(c) for c in r) for r in rows]
    return D
def check(p):
    D=load(p); n=len(D[0])
    assert all(sorted(r)==list(range(n)) for r in D), "not permutations"
    assert len(set(D))==len(D), "duplicate rows"
    pos=[{a:i for i,a in enumerate(r)} for r in D]
    bad=0; cnt3=Counter()
    for T in itertools.combinations(range(n),3):
        R=set(tuple(sorted(T,key=lambda a:ps[a])) for ps in pos)
        cnt3[len(R)]+=1
        # never condition
        nc=any(all(r[k]!=x for r in R) for x in T for k in range(3))
        # direct: no 3 voters (with repetition) yielding majority cycle
        cyc=False
        for v in itertools.product(R,repeat=3):
            def maj(a,b): return sum(r.index(a)<r.index(b) for r in v)>=2
            a,b,c=T
            if (maj(a,b) and maj(b,c) and maj(c,a)) or (maj(b,a) and maj(c,b) and maj(a,c)): cyc=True;break
        assert nc==(not cyc), ("Sen mismatch",T)
        if not nc: bad+=1
    hist=Counter()
    for S in itertools.combinations(range(n),6):
        Rs=set(tuple(sorted(S,key=lambda a:ps[a])) for ps in pos)
        hist[len(Rs)]+=1
    print(p, "orders",len(D),"n",n,"bad triples",bad,"triple-size hist",dict(cnt3))
    print("  six-set hist",dict(sorted(hist.items())),"min",min(hist),"nsets",sum(hist.values()))
for p in sys.argv[1:]: check(p)
