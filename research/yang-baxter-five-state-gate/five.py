"""Exact checks for the five-state gate."""
from itertools import product
from collections import defaultdict

def mul(x,y):
    v = (x if y&1 else 0) ^ (x<<1 if y&2 else 0)
    return v^7 if v&4 else v
def sq(x):
    return mul(x,x)
def chi(x):
    return 1 if x<2 else -1
def gate():
    # Matrix 4R. For fixed i the four choices of k give distinct s.
    R = {}
    for i,j in product(range(5),repeat=2):
        if max(i,j)==4:
            R[i,j]={(j,i):-4 if i==j else 4}
        else:
            R[i,j]={}
            for k in range(4):
                s = mul(2,i)^sq(k)
                t = mul(3,sq(i)^k)
                for h in range(4):
                    key = (s,h)
                    R[i,j][key] = chi(mul(j,k)^mul(h,t))
    return R
def act(M,v,p=0):
    d = defaultdict(int)
    for x,a in v.items():
        for y,b in M[x[p:p+2]].items():
            d[x[:p]+y+x[p+2:]]+=a*b
    return {k:c for k,c in d.items() if c}
def transpose(M):
    d=defaultdict(dict)
    for x,col in M.items():
        for y,b in col.items():
            d[y][x]=b
    return d
def check():
    R=gate()
    assert R==transpose(R)
    from pathlib import Path
    with Path(__file__).with_name("4R.txt").open() as f:
        assert [list(map(int,row.split())) for row in f]==[
            [R[x].get(y,0) for x in product(range(5),repeat=2)]
            for y in product(range(5),repeat=2)]
    G=defaultdict(dict)
    for (a,b),col in R.items():
        for (c,d),t in col.items():
            G[b,d][a,c]=t
    for M in [R,G]:
        T=transpose(M)
        for x in product(range(5),repeat=2):
            assert act(T,M[x])=={x:16}
    for side in (0,1):
        for i,j in product(range(5),repeat=2):
            def pair(a,k):
                return (a,k) if side else (k,a)
            assert sum(R[pair(i,k)].get(pair(j,k),0) for k in range(5))==(
                0 if i!=j else 4 if i<4 else -4)
    for x in product(range(5),repeat=3):
        v={x:1}
        assert act(R,act(R,act(R,v),1))==act(R,act(R,act(R,v,1)),1),x
    print('D=5 identities and both traces passed')

def pauli(v,i):
    x,z=v
    return i^x,chi(mul(z,i))
def labels(v):
    x,z=v
    return ((mul(2,x),mul(2,z)),(sq(z),mul(3,sq(x))),
            (sq(z),mul(2,sq(x))),(mul(3,x),mul(3,z)))
def obstruction():
    R=gate()
    b=list(product(range(4),repeat=2))
    # W(P x I) = +/- (P_a x P_c)W, and similarly for the other input.
    for v in b:
        a,c,f,d=labels(v)
        for side,(left,right) in enumerate(((a,c),(f,d))):
            sign=None
            for i,j in b:
                k,s=pauli(v,(i,j)[side])
                y=(k,j) if side==0 else (i,k)
                for (m,n),u in R[i,j].items():
                    p,r=pauli(left,m)
                    q,t=pauli(right,n)
                    ratio=s*R[y][p,q]*u*r*t
                    if sign is None:
                        sign=ratio
                    assert ratio==sign and abs(sign)==1
    for k in range(4):
        assert len({labels(v)[k] for v in b})==16
    from itertools import combinations
    count=0
    for subset in combinations(b[1:],3):
        if all(labels(v)[0] in subset for v in subset):
            count+=1
            assert any(labels(v)[2] not in subset for v in subset)
    assert count==5
    print('All 32 Pauli conjugations passed. None of 5 invariant lines survives both maps.')
def basis_test():
    # Conjugate by I x (H direct sum 1). Twice that one-site
    # matrix has entries +/-1 on A and entry 2 on the extra line.
    R=gate()
    T={(i,j):({(i,k):chi(mul(j,k)) for k in range(4)}
              if j<4 else {(i,4):2}) for i,j in R}
    p={}
    q={}
    for x in R:
        i,j=x
        col=act(T,act(R,T[x]))
        if max(x)<4:
            p[x]=(mul(2,i)^sq(j),mul(3,sq(i)^j))
            q[x]=(mul(2,i^sq(j)),sq(i)^mul(3,j))
            assert col=={p[x]:16}
        elif min(x)<4:
            assert len(col)==4
        else:
            assert col=={x:-16}
    def word(x,pair,order):
        for n in order:
            x=x[:n]+pair[n][x[n:n+2]]+x[n+2:]
        return x
    for i,j,k in product(range(4),repeat=3):
        x=i,j,k
        expected=(mul(2,i)^mul(3,sq(j)^k),sq(i)^sq(k),
                  mul(2,i^sq(j))^mul(3,k))
        for pair in [(p,p),(p,q)]:
            y=word(x,pair,(0,1,0))
            assert y==word(x,pair,(1,0,1))
            if pair[1] is q:
                assert y==expected
    print('H recovers the 4-state permutation. All 8 mixed columns now have 4 terms.')
    print('Both alternating and ordinary permutation braid tests passed.')

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    check()
    obstruction()
    basis_test()
