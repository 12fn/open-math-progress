# Independent auditor counter: build m x n octagon patch of the 4-8-8 lattice from
# octagon cycles (exact rational coords via Fraction), then count independent sets
# with a frontier DP over a pathwidth-friendly ordering. Also brute-force tiny cases.
from fractions import Fraction as F
import itertools, sys

def patch(m, n):
    # octagon (r,c), r<m rows, c<n cols, square cell [c,c+1]x[r,r+1]; vertices at 1/3,2/3 of each side
    t1, t2 = F(1,3), F(2,3)
    V = {}; E = set()
    def vid(p):
        if p not in V: V[p] = len(V)
        return V[p]
    for r in range(m):
        for c in range(n):
            x, y = c, r
            pts = [(x+t1,y),(x+t2,y),(x+1,y+t1),(x+1,y+t2),(x+t2,y+1),(x+t1,y+1),(x,y+t2),(x,y+t1)]
            ids = [vid(p) for p in pts]
            for k in range(8):
                a, b = ids[k], ids[(k+1)%8]
                E.add((min(a,b),max(a,b)))
    return V, E

def count(V, E):
    pos = {i:p for p,i in V.items()}
    order = sorted(V.values(), key=lambda i:(pos[i][0], pos[i][1]))  # sweep by x then y
    rank = {v:k for k,v in enumerate(order)}
    nb = {v:set() for v in V.values()}
    for a,b in E: nb[a].add(b); nb[b].add(a)
    last = {v: max([rank[v]]+[rank[u] for u in nb[v]]) for v in nb}
    states = {frozenset(): 1}
    for k,v in enumerate(order):
        new = {}
        for S,c in states.items():
            # exclude v
            new[S] = new.get(S,0)+c
            if not (nb[v] & S):
                S2 = S | {v}
                new[S2] = new.get(S2,0)+c
        # drop vertices whose all neighbours processed
        states = {}
        for S,c in new.items():
            S2 = frozenset(u for u in S if last[u] > k)
            states[S2] = states.get(S2,0)+c
    return sum(states.values())

def brute(V,E):
    nv=len(V); tot=0
    for mask in range(1<<nv):
        if all(not((mask>>a)&1 and (mask>>b)&1) for a,b in E): tot+=1
    return tot

if __name__=="__main__":
    for m,n in [(1,1),(1,2),(2,1),(2,2)]:
        V,E=patch(m,n); print("brute",m,n,len(V),len(E),brute(V,E),count(V,E))
    N=int(sys.argv[1]) if len(sys.argv)>1 else 9
    out=open("my_free.txt","w")
    for n in range(1,N+1):
        row=[]
        for m in range(1,N+1):
            V,E=patch(m,n); assert len(V)==2*m*(n+1)+2*n*(m+1)
            row.append(str(count(V,E)))
        out.write(" ".join(row)+"\n"); out.flush(); print(n,flush=True)
