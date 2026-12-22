"""Does scaling the unit vector by sqrt(lambda) or lambda rescue the conjecture?  Exhaustive, floating point."""
from enumerate_graphs import *
for m,n in ((2,2),(2,3),(3,3),(2,4),(3,4),(2,5),(4,4),(3,5),(3,6),(4,5),(3,7),(3,8),(3,12),(4,7),(4,8)):
    U=subsets(m);best={};
    for rows in comps(n,len(U)):
        rows=rows[canonical(rows,U)];ok,l,a,b=evaluate(rows,U);rows=rows[ok]
        for t,(r,o) in enumerate(((a,b),(b,a))):
            s=scores(r,o)[:,0]
            for nm,f in (("sqrt",l**.5),("lam",l)):
                i=(s*f).argmax();best[t,nm]=max(best.get((t,nm),(-9,None)),((s*f)[i],show(m,rows[i]+1)))
    for t in ((0,1) if m<n else (0,)):
        ok,l,a,b=evaluate(Hrows(m,n,bool(t)),U);h=scores(*((b,a) if t else (a,b)))[0,0]
        for nm,f in (("sqrt",l[0]**.5),("lam",l[0])):
            v,g=best[t,nm]
            print((m,n) if t==0 else (n,m),nm,"H" if v<h*f+1e-9 else f"H FAILS {v:.5f}>{h*f:.5f} by {g}")
