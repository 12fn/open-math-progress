"""Finite full-rank certificates for the enlarged systems in parameter.md."""
from itertools import combinations
from math import factorial, isqrt
from boxes import add, boxes, unit, Box
from systems import powers, circuits, moment_poly, neg
from evaluate import residual

MOD = 1000000007


def require(ok,label):
    if not ok:
        raise AssertionError(label)


def rank_at(rows):
    # Reduce by unit pivots. A full set modulo a prime certifies rank over Q.
    pivots = {}
    for row in rows:
        r = {j:v%MOD for j,v in row.items() if v%MOD}
        while r:
            i = min(r)
            if i not in pivots:
                inv = pow(r[i],-1,MOD)
                pivots[i] = {j:x*inv%MOD for j,x in r.items()}
                break
            a = r[i]
            for j,v in pivots[i].items():
                t = (r.get(j,0)-a*v)%MOD
                if t:
                    r[j] = t
                else:
                    r.pop(j,None)
    return len(pivots)


def certify(b):
    # Work in the actual residual dimension and use the actual local shifts.
    cols = b.cols
    shifts = circuits(cols)
    dim,d = len(b.start),len(cols)
    P = max(max(a+v) for c,a,v in shifts)
    M = dim*P
    m = sum(b.start)+dim**2*factorial(dim)*dim**dim*(sum(b.start)+P+1)+1
    idx = {u:i for i,u in enumerate(p for j in range(M+1)
                                     for p in powers(d,j))}
    w = [(2*P+1)**(dim-i-1) for i in range(dim)]

    def rows(eps):
        for u in idx:
            if sum(u)<M:
                row = {idx[u]:m-sum(b.start)}
                for i,g in enumerate(cols):
                    row[idx[add(u,unit(d,i))]] = -sum(g)
                yield row
        for c,a,v in shifts:
            for j in range(M-sum(a)+1):
                for u in powers(d,j):
                    p = moment_poly(cols,b.start,a,(0,)*d,u)
                    if sum(a)==sum(v):
                        h = sum((x-y)*k for x,y,k in zip(a,v,w))
                        require(h>0,('tie',c,a,v,w))
                        fac = pow(eps,h,MOD)
                        for t,k in moment_poly(cols,b.start,v,c,u).items():
                            p[t] = p.get(t,0)-fac*k
                    yield {idx[t]:k for t,k in p.items()}

    for eps in [0,2]:
        require(rank_at(rows(eps))==len(idx),('rank',b,M,m,eps))
    return len(idx)


def main():
    require(all(MOD%i for i in range(2,isqrt(MOD)+1)),'prime')
    for q in [3,4,5]:
        ns = [certify(b) for b in boxes(q)]
        print(f'q={q}  {len(ns)} root boxes, {sum(ns)} columns, max {max(ns)}, full ranks at 0 and 2')
    tied = set()
    for b in boxes(6):
        for sub in combinations(range(len(b.cols)),2):
            cols = tuple(b.cols[i] for i in sub)
            if any(sum(a)==sum(v) for _,a,v in circuits(cols)):
                tied.add(Box(b.start,b.score,cols,tuple(b.scores[i] for i in sub)))
    require(tied,'equal-size shifts missing')
    ns = [certify(b) for b in sorted(tied)]
    print(f'q=6  {len(ns)} two-column faces with tied shifts, {sum(ns)} columns, full ranks at 0 and 2')
    # Separate test of the triangular solution including tied shifts. Each
    # face belongs to a distinct packing subset. Compare all regular moments.
    stats = {}
    residual(16,6,roots=tuple(sorted(tied)),check=True,stats=stats)
    print('q=6 restricted moments',stats)
    print('PASS')


if __name__=='__main__':
    main()
