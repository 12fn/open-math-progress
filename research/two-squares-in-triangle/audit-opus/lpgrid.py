# Independent global check: for fixed rotations (ta,tb) and separating direction phi the problem is an LP
# in (cxA,cyA,s,cxB,cyB,t,c). Grid all three angles and solve exactly-feasible LPs (HiGHS).
import numpy as np, sys
from scipy.optimize import linprog
r3=np.sqrt(3.0); NORM=np.array([[0,-1],[r3/2,.5],[-r3/2,.5]]); OFF=r3/6; TARGET=18-10*r3
SG=np.array([[1,1],[1,-1],[-1,1],[-1,-1]])/2.0
def lp(ta,tb,phi):
    rows=[];rhs=[]
    n=np.array([np.cos(phi),np.sin(phi)])
    for (th,base,sgn) in ((ta,0,1),(tb,3,-1)):
        e=np.array([np.cos(th),np.sin(th)]); f=np.array([-e[1],e[0]])
        for g in SG:
            off=g[0]*e+g[1]*f      # vertex = center + size*off
            for u in NORM:          # u.(c + size*off) <= OFF
                row=np.zeros(7); row[base:base+2]=u; row[base+2]=u@off; rows.append(row); rhs.append(OFF)
            # A: n.v >= c  ->  -n.c_A - s n.off + c <= 0 ; B: n.v <= c
            row=np.zeros(7); row[base:base+2]=-sgn*n; row[base+2]=-sgn*(n@off); row[6]=sgn; rows.append(row); rhs.append(0)
    res=linprog(c=[0,0,-1,0,0,-1,0],A_ub=np.array(rows),b_ub=rhs,bounds=[(None,None)]*2+[(0,None)]+[(None,None)]*2+[(0,None),(None,None)],method='highs')
    return -res.fun if res.status==0 else -1
deg=float(sys.argv[1]); part=int(sys.argv[2]); nparts=int(sys.argv[3])
A=np.arange(0,90,deg); P=np.arange(0,360,deg)
best=[]
for i,ta in enumerate(A):
    if i%nparts!=part: continue
    for tb in A:
        for ph in P:
            v=lp(np.radians(ta),np.radians(tb),np.radians(ph)); best.append((v,ta,tb,ph))
best.sort(reverse=True)
print("top:",[(round(b[0],15),b[1],b[2],b[3]) for b in best[:6]])
print("max-target",best[0][0]-TARGET)
