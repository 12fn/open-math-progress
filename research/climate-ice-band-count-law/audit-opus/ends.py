"""Exact ends of the forcing windows of even N by direct shooting: settles which types exist at |Q-Q*|=0.05 that the scan missed."""
from partB import *
def go(t):
    m,s=t; return t,sorted([even(m,s,m)-Qs,even(m,s,m+1)-Qs])
with Pool(4) as p:
    for (m,s),e in p.imap(go,[(m,s) for m in (45,90,175,177,180,181,182,183,184) for s in (1,-1)]):
        print('N',2*m,'icy' if s<0 else 'warm','equator: Q-Q* from',mp.nstr(e[0],9),'to',mp.nstr(e[1],9),'exists at -0.05/+0.05:',e[0]<-.05,e[1]>.05,flush=True)
