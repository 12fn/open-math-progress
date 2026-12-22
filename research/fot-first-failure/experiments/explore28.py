from itertools import combinations,product
from random import Random
def design28():
    V=list(product(range(3),repeat=3))
    zero=V[0]
    def add(a,b): return tuple((x+y)%3 for x,y in zip(a,b))
    def neg(a):return tuple((-x)%3 for x in a)
    def direction(a):return min(a,neg(a))
    def diff(K):return {direction(add(x,neg(y))) for x,y in combinations(K,2)}
    K=[zero,V[1],V[3],V[9]]
    for w in combinations(V[1:],3):
        W=[zero]+list(w)
        if len(diff(K)|diff(W))==12:break
    else:raise ValueError
    u,=set(direction(v) for v in V[1:])-(diff(K)|diff(W))
    B=[frozenset(V.index(add(v,x)) for x in X) for X in (K,W) for v in V]
    lines={frozenset([V.index(v),V.index(add(v,u)),V.index(add(v,neg(u)))]) for v in V}
    B.extend(line|{27} for line in sorted(lines,key=sorted))
    print(K,W,u)
    return B
def color(B):
    rng=Random(5)
    v=max(map(max,B))+1
    L=[{h for h,b in enumerate(B) if i in b} for i in range(v)]
    def score(A):return sum(max(0,4-len(l&A),4-len(l-A)) for l in L)
    for _ in range(1000):
        A=set(rng.sample(range(len(B)),len(B)//2))
        for _ in range(500):
            if not score(A):return A
            b=rng.randrange(len(B))
            if score(A^{b})<=score(A):A^={b}
def write(B,C,A):
    with open("input28","w") as f:
        print(max(map(max,B))+1,len(B),file=f)
        for h,b in enumerate(B):print(int(h in A),*sorted(b),file=f)
        print(len(C),*sorted(C),file=f)
if __name__=="__main__":
    B=design28()
    A=color(B)
    C={0,1,2,3,6,9}
    print(A)
    write(B,C,A)
