"""Largest single unit-Euclid Perron coordinate in the root part over all connected bipartite graphs, versus H."""
from enumerate_graphs import *
for m,n in [(2,n) for n in range(2,16)]+[(3,n) for n in range(3,17)]+[(4,n) for n in range(4,12)]+[(5,5),(5,6),(5,7),(5,8)]:
    U=subsets(m);best=[(-9,None)]*2
    for rows in comps(n,len(U)):
        rows=rows[canonical(rows,U)];ok,l,a,b=evaluate(rows,U);rows=rows[ok]
        if not len(rows): continue
        for t,r in enumerate((a,b)):
            y=r.max(1);i=y.argmax()
            if y[i]>best[t][0]+1e-12: best[t]=(y[i],show(m,rows[i]+1))
    for t in ((0,1) if m<n else (0,)):
        ok,l,a,b=evaluate(Hrows(m,n,bool(t)),U);h=(b if t else a)[0,0]
        print((m,n) if t==0 else (n,m),"H" if best[t][0]<h+1e-11 else f"H FAILS {best[t][0]:.9f}>{h:.9f} by {best[t][1]}",flush=True)
