"""(a) contour-count threshold: N(beta) on a grid from 1 to 200 and bisection of the last change, headline lenses.
(b) stability of the N=2 stack inside the even lenses. (c) simG truncations kmax=1..12: are lower real parts distinct?"""
from named_lenses import *
import numpy as np, math
def thr(L,final):
    grid=[mpf(10)**(mpf(j)/8) for j in range(0,20)]   # 1 .. 237
    Ns=[]
    for b in grid:
        try: Ns.append(count(L,b)[0])
        except Exception as ex: Ns.append('E')
    k=max([j for j in range(len(grid)) if Ns[j]!=final],default=-1)
    if k<0: return Ns,None
    a,c=grid[k],grid[k+1]
    for _ in range(12):
        m=(a+c)/2
        try: n=count(L,m)[0]
        except Exception: n='E'
        if n==final: c=m
        else: a=m
    return Ns,mp.nstr(c,6)
for kmax in range(1,13):
    c=[0]*(2*kmax+1)
    for k in range(kmax+1): c[2*kmax-2*k]=2.0**-k/math.factorial(k)
    r=np.roots(c); lo=sorted(z.real for z in r if z.imag<0)
    print('simG kmax',kmax,'poles',len(r),'min |Im|',round(min(abs(r.imag)),4),'min gap of lower real parts',round(min(np.diff(lo)),4) if len(lo)>1 else '-')
for d,c in [(2.1,-1.25),(1.9,-1.4),(2,-1.2),(2,-0.6)]:
    L=Lens([quad(1,mpf(4)/3),quad(mpf(d),mpf(c))],1); print('even perturbation',d,c,'N(1e5)=',count(L,1e5)[0],flush=True)
for nm in ['R k=1','R k=-1','G k=1','G k=-1','4/((1+z2)(4+z2)) k=1','4/((1+z2)(4+z2)) k=-1','R k=5','R k=-5','R k=-0.5','R k=-10']:
    L=next((L for L,e in T if L.name==nm),None)
    if L is None: L=Lens([quad(1,mpf(1))],nm.split('=')[1],name=nm)
    f=4 if nm[0]=='G' else 2
    print(nm,'final',f,*thr(L,f),flush=True)
