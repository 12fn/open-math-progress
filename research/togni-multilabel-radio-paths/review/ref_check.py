#!/usr/bin/env python3
# Independent referee checker. Usage: ref_check.py cert [--tight]
import sys
from fractions import Fraction
from itertools import combinations
def load(fn):
    with open(fn) as f:
        h=f.readline().split()
        k=int(h[1]); R=int(h[3]); p=int(h[5]); q=int(h[7]); w=list(map(int,h[9:]))
        assert h[0]=='k' and h[2]=='rows' and h[4]=='p' and h[6]=='q' and h[8]=='weights' and len(w)==R
        N=int(f.readline().split()[1]); phi={}
        for _ in range(N):
            t=list(map(int,f.readline().split())); assert len(t)==k+1
            key=tuple(t[:k]); assert key not in phi; phi[key]=t[k]
        assert f.read().strip()==''
    return k,R,p,q,w,phi
def main():
    fn=sys.argv[1]; k,R,p,q,w,phi=load(fn)
    rows=lambda c:[y for y in range(R) if c>>y&1]
    # columns: subsets with pairwise |y-y'|>=k+1
    cols=[]
    for c in range(1<<R):
        r=rows(c)
        if all(b-a>=k+1 for a,b in zip(r,r[1:])): cols.append(c)
    # compat[d]: pairs at column distance d
    def ok(c1,c2,d):
        return all(abs(a-b)+d>=k+1 for a in rows(c1) for b in rows(c2))
    comp={d:{c:[c2 for c2 in cols if ok(c,c2,d)] for c in cols} for d in range(1,k+1)}
    compset={d:{c:set(v) for c,v in comp[d].items()} for d in comp}
    wt={c:sum(w[y] for y in rows(c)) for c in cols}
    def ext(win,L):
        if len(win)==L: yield tuple(win); return
        for c in (comp[1][win[-1]] if win else cols):
            if all(c in compset[d][win[-d]] for d in range(2,min(k,len(win))+1)):
                win.append(c); yield from ext(win,L); win.pop()
    st=set(ext([],k))
    print(f"{fn}: k={k} R={R} p/q={p}/{q} cols={len(cols)} valid k-windows={len(st)} cert states={len(phi)}")
    assert st==set(phi), "state set mismatch"
    nw=0; viol=0; tight=[]
    for win in ext([],k+1):
        nw+=1
        s=phi[win[1:]]-phi[win[:k]]-(q*wt[win[k]]-p)
        if s<0: viol+=1
        if s==0: tight.append(win)
    print(f"  (k+1)-windows={nw} violations={viol} tight={len(tight)} Phi={max(phi.values())-min(phi.values())} wmax={max(wt.values())}")
    Phi=max(phi.values())-min(phi.values()); wmax=max(wt.values())
    Cb=k*(wmax-Fraction(p,q))+Fraction(Phi,q); print("  C_b =",Cb, "waste R-p/q =",R-Fraction(p,q))
    # weights from geometry
    if k%2==0:
        r=k//2; c=R-r
        g=[sum(1 for dx in range(-r,r+1) for dy in range(-r,r+1) if abs(dx)+abs(dy)<=r and y+dy<=c-1) for y in range(R)]
        print("  discrete-ball weights (rows<=%d):"%(c-1),g,"match" if g==w else "MISMATCH")
        gn=sum(1 for dx in range(-r,r+1) for dy in range(-r,r+1) if abs(dx)+abs(dy)<=r and R+dy<=c-1)
        print("  weight for row R (must be 0):",gn)
    elif k==3:
        # quarter-triangles: unit square [i,i+1]x[j,j+1] cut by diagonals; centroids
        g=[]
        for y in range(R+1):
            cnt=0
            for i in range(-4,4):
                for j in range(-4,10):
                    for cx,cy in ((i+Fraction(1,2),j+Fraction(1,6)),(i+Fraction(1,2),j+Fraction(5,6)),(i+Fraction(1,6),j+Fraction(1,2)),(i+Fraction(5,6),j+Fraction(1,2))):
                        if abs(cx)+abs(cy-y)<2 and cy<2: cnt+=1
            g.append(Fraction(cnt,4))
        print("  diamond areas below y=2 for rows 0..R:",[str(x) for x in g],"match" if g[:R]==w and g[R]==0 else "MISMATCH")
    if '--tight' in sys.argv:
        Lat={(0,1,0),(1,0,4),(0,4,0),(4,0,1)}
        E={}
        for win in tight: E.setdefault(win[:k],set()).add(win[1:])
        latE={(a,b) for a in Lat for b in E.get(a,()) if b in Lat}
        cyc={((0,1,0),(1,0,4)),((1,0,4),(0,4,0)),((0,4,0),(4,0,1)),((4,0,1),(0,1,0))}
        print("  fact1 tight edges inside Lat == the 4-cycle:",latE==cyc, len(latE))
        non=[s for s in phi if s not in Lat]
        # acyclic on non-Lat: Kahn
        indeg={s:0 for s in non}
        for a in non:
            for b in E.get(a,()):
                if b in indeg: indeg[b]+=1
        Q=[s for s in non if indeg[s]==0]; seen=0
        while Q:
            a=Q.pop(); seen+=1
            for b in E.get(a,()):
                if b in indeg:
                    indeg[b]-=1
                    if indeg[b]==0: Q.append(b)
        print("  fact2 tight graph on %d non-Lat states acyclic:"%len(non),seen==len(non))
        # leave and return
        reach=set(); stack=[b for a in Lat for b in E.get(a,()) if b not in Lat]
        exits=list(stack)
        while stack:
            a=stack.pop()
            if a in reach: continue
            reach.add(a)
            for b in E.get(a,()):
                if b not in Lat: stack.append(b)
        back=[a for a in reach if any(b in Lat for b in E.get(a,()))]
        print("  fact3 no tight walk leaves Lat and returns:",not back,"(exits from Lat: %d, reachable non-Lat: %d)"%(len(exits),len(reach)))
        print("  tight edges:"); 
        for a in sorted(E): print("   ",a,"->",sorted(E[a]))
main()
