"""n1=2, n0=2l+2: H against D (root and one more P0 vertex joined to both, l private leaves on each).
Exact rational bounds for unscaled scores and a direct test for scaling by lambda. The square-root scaling
follows for the stated wins by eigenvalue ordering. The optional numerical cross-check needs NumPy."""
from fractions import Fraction as Q
from exact_family import sq
r5=(sq(Q(5),0),sq(Q(5),1))
phi=tuple((1+x)/2 for x in r5)
def bounds(l):
    k=(sq(Q(1,2)+1/r5[1],0),sq(Q(1,2)+1/r5[0],1))
    h2=tuple(l+1+x for x in phi);h=(sq(h2[0],0),sq(h2[1],1));g=(sq(Q(l+4),0),sq(Q(l+4),1))
    G=((l+2)/g[1]-1,(l+2)/g[0]-1)
    Hh=(k[0]*((l+2+1/(1+phi[1]))/h[1]-1),k[1]*((l+2+1/(1+phi[0]))/h[0]-1))
    return G,Hh,g,h
if __name__=="__main__":
    win=[];
    for l in range(1,90):
        G,Hh,g,h=bounds(l)
        if G[0]>Hh[1]: win.append(l)
        else: assert G[1]<Hh[0],l
    assert win==list(range(44,90))                                                       # Proposition 4
    print("Euclid: D beats H exactly for n0=2l+2 with l in",win[0],"..",win[-1],"(l<=89)","no gaps" if len(win)==win[-1]-win[0]+1 else win)
    lam=[l for l in range(1,90) if (lambda G,Hh,g,h:G[0]*g[0]>Hh[1]*h[1])(*bounds(l))]
    print("scaled by lambda: certified wins from l =",lam[0],"no gaps" if len(lam)==lam[-1]-lam[0]+1 else lam)
    try: import numpy as np
    except ImportError: raise SystemExit(0)   # exact part done; the cross-check below is optional
    for l in (1,5,20,39,60):
        n0=2*l+2
        for nb,i in (([[0]+list(range(1,l+1))+[n0-1],[0]+list(range(l+1,2*l+1))],1),([[0,1]+list(range(2,l+2)),[0,1]+list(range(l+2,2*l+2))],0)):
            A=np.zeros((n0+2,)*2)
            for j,s in enumerate(nb):
                for v in s:A[v,n0+j]=A[n0+j,v]=1
            y=np.abs(np.linalg.eigh(A)[1][:,-1]);c=(n0+2)*y[0]-y.sum()
            assert abs(c-float(bounds(l)[i][0]))<1e-10
    print("closed forms agree with the eigensolver")
