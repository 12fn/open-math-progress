#!/usr/bin/env python3
"""Checker 1 (Python) for boundary-potential certificates.  Independent of comp/strip.c.

Certificate: header 'k K rows R p P q Q weights w_0..w_{R-1}', then 'states N', then N lines 'mask_1 .. mask_K phi'.
A *column* is a subset of rows {0..R-1} (bitmask).  A *window* is a sequence of columns such that all points
(i,y) (y in column i) are pairwise at L1 distance >= K+1.
CLAIM checked:  (1) the listed states are exactly the valid windows of K columns;
                (2) for every valid window (c_0..c_K):  Q*wt(c_K) - P + phi(c_0..c_{K-1}) <= phi(c_1..c_K);
                (3) the weights equal the geometric weights (see geomweights) unless --noweights.
With --tight (used for k=3): also checks the tight-graph structure claims (see code).
Prints OK lines or exits 1.
"""
import sys, itertools
def geomweights(K,R):
    if K%2==0:      # discrete L1 ball radius r=K/2; region = rows <= c-1, c=R-r
        r=K//2; c=R-r
        return [sum(2*(r-abs(j))+1 for j in range(-r,r+1) if y+j<=c-1) for y in range(R)]
    else:           # continuous open L1 diamond radius r=(K+1)/2 (area 2r^2); region y<c, c=R-r
        r=(K+1)//2; c=R-r; out=[]
        for y in range(R):
            h=c-y
            if h>=r: a=2*r*r
            elif h>=0: a=2*r*r-(r-h)**2
            elif h>=-r: a=(r+h)**2
            else: a=0
            out.append(a)
        return out
def pts(mask,R): return [y for y in range(R) if mask>>y&1]
def okwin(cols,R,K):
    P=[(i,y) for i,m in enumerate(cols) for y in pts(m,R)]
    return all(abs(a[0]-b[0])+abs(a[1]-b[1])>=K+1 for a,b in itertools.combinations(P,2))
def main():
    fn=sys.argv[1]; flags=sys.argv[2:]
    L=open(fn).read().split('\n')
    h=L[0].split(); K=int(h[1]); R=int(h[3]); P=int(h[5]); Q=int(h[7]); wts=[int(x) for x in h[9:]]
    assert len(wts)==R and Q>0
    N=int(L[1].split()[1]); phi={}
    for ln in L[2:2+N]:
        t=[int(x) for x in ln.split()]; assert len(t)==K+1
        assert tuple(t[:K]) not in phi; phi[tuple(t[:K])]=t[K]
    assert len(phi)==N
    if '--noweights' not in flags:
        if wts!=geomweights(K,R): print("FAIL: weights are not the geometric weights",geomweights(K,R)); sys.exit(1)
    colsets=[m for m in range(1<<R) if okwin([m],R,K)]
    wt={m:sum(wts[y] for y in pts(m,R)) for m in colsets}
    # all valid K-windows, by brute force from the definition
    P1={m:pts(m,R) for m in colsets}
    def okext(w,m):   # w valid window, m valid column: is w+(m,) valid?  (only new pairs need testing)
        n=len(w)
        for i,c in enumerate(w):
            d=n-i
            if d>K: continue
            for y in P1[c]:
                for z in P1[m]:
                    if d+abs(y-z)<K+1: return False
        return True
    wins=[(m,) for m in colsets]
    for _ in range(K-1):
        wins=[w+(m,) for w in wins for m in colsets if okext(w,m)]
    if set(wins)!=set(phi): print("FAIL: state set mismatch",len(wins),len(phi)); sys.exit(1)
    nedge=0; tight=[]
    for w in wins:
        for m in colsets:
            if okext(w,m):
                nedge+=1; t=w[1:]+(m,)
                sl=phi[t]-phi[w]-(Q*wt[m]-P)
                if sl<0: print("FAIL: inequality violated at",w,m); sys.exit(1)
                if sl==0: tight.append((w,t))
    rng=max(phi.values())-min(phi.values())
    r=K//2 if K%2==0 else (K+1)//2
    print(f"OK[check1] {fn}: k={K} rows={R} states={N} windows(K+1 cols)={nedge}: weighted mean <= {P}/{Q} per column; "
          f"region height {R} => waste >= {R}-{P}/{Q} = {(R*Q-P)}/{Q}; potential range {rng}; max column weight {max(wt.values())}")
    if '--tight' in flags:
        # lattice states: columns pattern {r0},{},{r1},{} where row sets given by masks 1 (row 0) and 4 (row 2)
        Lat=[(0,1,0),(0,4,0),(1,0,4),(4,0,1)]
        assert all(s in phi for s in Lat)
        adj={}
        for u,v in tight: adj.setdefault(u,[]).append(v)
        inL=[(u,v) for u,v in tight if u in Lat and v in Lat]
        exp={((0,1,0),(1,0,4)),((1,0,4),(0,4,0)),((0,4,0),(4,0,1)),((4,0,1),(0,1,0))}
        if set(inL)!=exp: print("FAIL: tight edges inside lattice set differ",inL); sys.exit(1)
        # states reachable from Lat outside Lat (never re-entering) and no return
        seen=set(); st=[v for u in Lat for v in adj.get(u,[]) if v not in Lat]
        while st:
            u=st.pop()
            if u in seen: continue
            seen.add(u)
            for v in adj.get(u,[]):
                if v in Lat: print("FAIL: tight walk leaves and re-enters lattice set"); sys.exit(1)
                st.append(v)
        # tight graph minus Lat is acyclic (Kahn)
        nodes=[s for s in phi if s not in Lat]; indeg={s:0 for s in nodes}
        for u,v in tight:
            if u not in Lat and v not in Lat: indeg[v]+=1
        q=[s for s in nodes if indeg[s]==0]; cnt=0
        while q:
            u=q.pop(); cnt+=1
            for v in adj.get(u,[]):
                if v in indeg:
                    indeg[v]-=1
                    if indeg[v]==0: q.append(v)
        if cnt!=len(nodes): print("FAIL: tight graph outside lattice set has a cycle"); sys.exit(1)
        print(f"OK[check1] tight structure: {len(tight)} tight windows; the 4 lattice states carry exactly the 4-cycle "
              f"{{0}},{{}},{{2}},{{}}; tight graph outside them is acyclic ({len(nodes)} states); no tight walk leaves and re-enters")
main()
