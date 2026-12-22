"""Formal linear stability index for the step albedo. Linearising co-albedo jumps gives point sources
c_i = Q s(z_i)|jump|/|dT/dx(z_i)|; number of unstable modes = number of eigenvalues > 1 of sqrt(c_i)G(z_i,z_j)sqrt(c_j),
G the Green function of L on the whole sphere. (Heat capacity does not change this count.)"""
import json,numpy as np
from mpmath import mp,mpf,legenp,sqrt,mpf,diff,acos
mp.dps=20
B=mpf('2.09');D=mpf('.208')*B; nu=-mpf(1)/2+mp.sqrt(mpf(1)/4-B/D)     # nu(nu+1) = -B/D
Pn=lambda x: mp.re(mp.hyp2f1(-nu,nu+1,1,(1-x)/2))   # regular at x=1
W=2*mp.re(Pn(mpf(0))*diff(Pn,0))                     # p*(u'v-uv') with v=Pn(x), u=Pn(-x): at 0 -> -2 P P'
c=float(mp.sin(mp.pi/8))
import sys
from hp import match
ROWS=[]
for a in open(sys.argv[1]):
    q,te,tp=map(float,a.split()[:3]); m=match(te,tp,mpf(repr(q))); 
    if m[4]>mpf(10)**-20: print('no solution near',a.strip()); continue
    ROWS.append((q,m[0],m[1],m[2][2]+m[3][2]))
for q,te,tp,ed in ROWS:
    r=(te,tp)

    if not ed: print(f'Q {q} {float(r[0]):12.6f} no edges: stable'); continue
    from hp import land,ocean
    l=land(mpf(r[0]),mpf(repr(q))); o=ocean(mpf(r[1]),mpf(repr(q)))
    E=[(mp.cos(t),abs(d)/mp.sin(t),mpf('.3')) for t,d in l[2]]+[(mp.cos(t),abs(d)/mp.sin(t),mpf('.54')) for t,d in o[2]]
    E=E+[(-x,s,j) for x,s,j in E]; E.sort()
    v=[Pn(x) for x,_,_ in E]; u=v[::-1]
    w=[mp.sqrt(mpf(repr(q))*(mpf('1.239')-mpf('.716')*x*x)*j/s) for x,s,j in E]
    n=len(E); M=np.array([[float(w[i]*w[j]*u[min(i,j)]*v[max(i,j)]/(-W*D)) for j in range(n)] for i in range(n)])
    e=np.linalg.eigvalsh(M); k=int((e>1).sum())
    print(f'Q {q} {float(r[0]):12.6f} edges {n:3d} unstable modes {k:3d}  top eig {e[-1]:.3g}  nearest to 1: {e[np.argmin(abs(e-1))]:.4f}')
