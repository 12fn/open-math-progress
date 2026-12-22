# raw physical Hill equations, DOP853, no regularisation: x''=2y'+3x-x/r^3, y''=-2x'-y/r^3, z''=-z-z/r^3
from shoot import *
from scipy.integrate import solve_ivp
def f(t,Y):
    x,y,z,a,b,c=Y;r3=(x*x+y*y+z*z)**1.5
    return [a,b,c,2*b+3*x-x/r3,-2*a-y/r3,-z-z/r3]
for idx,q,p,a,b,s,ent in [(0,3,1,.38,.41,'.05',0),(0,3,1,.38,.41,'.05',1),(0,4,1,.32,.35,'.05',0),(0,5,1,.27,.32,'.05',0),(0,6,1,.22,.27,'.05',0),(0,8,1,.17,.21,'.05',0)]:
    es=find_e(idx,L(p)/q,a,b);en=rows(q)[ent];s=L(s)
    k,e,r=shoot(q,en,s,es,srcline(es,idx,en[0]));X,y0,out=orbit(e,k,s,en[0],q)
    p0=physical(e,y0).astype(float);T=float(out[-1][8]);n=dpass(q);h=float(h_of_e(e))
    G=2/np.sqrt(p0[:3]@p0[:3])+3*p0[0]**2-p0[2]**2-p0[3:]@p0[3:]
    S=solve_ivp(f,(0,T),p0,method='DOP853',rtol=1e-13,atol=1e-15,t_eval=[float(out[n-1][8]),T],dense_output=False)
    m,F=S.y[:,0],S.y[:,1]
    print(q,p,en,'h',h,'Gamma err',G-(2/h-h*h),'closure raw',np.abs(F-p0).max(),'mid pos/vel',m,'nfev',S.nfev,flush=True)
