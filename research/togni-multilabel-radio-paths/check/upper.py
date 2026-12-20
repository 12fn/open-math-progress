#!/usr/bin/env python3
"""Upper bounds: the labelling f(v_i) = { s*j + (d*i mod s) : j=0..m-1 } is an (m,k)-radio labelling of every path,
with span s*m-1.  Equivalent to: for a=0..k and all integers b, (a,b)!=(0,0): |d*a + s*b| >= k+1-a.  Checks this directly,
and also brute-forces the labelling definition on P_60 for m=1..3."""
import sys, itertools
for k,s,d in [(2,5,2),(3,8,3),(4,13,5),(6,25,7),(8,41,9)]:
    assert s==-(-(k+1)**2//2)
    ok=all(abs(d*a+s*b)>=k+1-a for a in range(0,k+1) for b in range(-2*k-2,2*k+3) if (a,b)!=(0,0))
    ok2=True
    for m in (1,2,3):
        f=[[s*j+(d*i)%s for j in range(m)] for i in range(60)]
        P=[(i,c) for i in range(60) for c in f[i]]
        ok2&=all(abs(c1-c2)>=k+1-abs(i1-i2) for (i1,c1),(i2,c2) in itertools.combinations(P,2))
        ok2&=max(c for _,c in P)==s*m-1 and min(c for _,c in P)==0
    print(f"k={k} s={s} d={d}: lattice condition {'OK' if ok else 'FAIL'}; brute force P_60, m<=3: {'OK' if ok2 else 'FAIL'}")
    if not (ok and ok2): sys.exit(1)
