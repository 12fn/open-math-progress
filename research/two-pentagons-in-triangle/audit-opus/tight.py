# Re-solve the best LPs found with tight HiGHS tolerances and measure the true constraint violation.
import numpy as np, lpsearch as L
from scipy.optimize import linprog, minimize
M=L.M
def lp_tight(th1,th2,phi):
    O1,O2=L.offs(th1),L.offs(th2); n=np.array([np.cos(phi),np.sin(phi)]); A=[];b=[]
    for k,O in enumerate((O1,O2)):
        for v in O:
            for g,hh in zip(L.G,L.h):
                row=np.zeros(7); row[k]=g@v; row[2+2*k:4+2*k]=g; A.append(row); b.append(hh)
    for v in O1: row=np.zeros(7); row[0]=n@v; row[2:4]=n; row[6]=-1; A.append(row); b.append(0)
    for v in O2: row=np.zeros(7); row[1]=-(n@v); row[4:6]=-n; row[6]=1; A.append(row); b.append(0)
    A=np.array(A); b=np.array(b)
    r=linprog([-1,-1,0,0,0,0,0],A_ub=A,b_ub=b,bounds=[(0,None),(0,None)]+[(None,None)]*5,method='highs',
              options={'primal_feasibility_tolerance':1e-10,'dual_feasibility_tolerance':1e-10})
    viol=max(0,(A@r.x-b).max()); return -r.fun, viol
def best_phi(th1,th2):
    out=[]
    for base in (th1,th2):
        for j in range(5):
            for s in (0,np.pi):
                phi=base+2*np.pi*j/5+np.pi/5+s; out.append(lp_tight(th1,th2,phi))
    return max(out)
for t1,t2 in []:
    v,viol=best_phi(np.radians(t1),np.radians(t2))
    # a feasible lower bound after removing violation: shrinking both pentagons by viol/(min wall coeff) keeps it within the excess bound
    print(f"th=({t1},{t2}) tight LP value {v:.16f} excess {v-M:+.3e} max violation {viol:.1e}")
# tight-tolerance local search around the suspicious point
f=lambda x:-best_phi(*x)[0]
r=minimize(f,np.radians([66,30.00001]),method='Nelder-Mead',options={'xatol':1e-12,'fatol':1e-16,'maxiter':300})
print("tight NM best",-r.fun,"excess",-r.fun-M,"at deg",np.degrees(r.x))
v,viol=best_phi(*r.x); print("at NM point: value",v,"viol",viol)
# rigorous-ish repair: shrink both pentagons about their centres by factor (1-eps) where eps covers the violation
