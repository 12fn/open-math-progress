# (i) direct test of inequalities (4),(6)-type and horizontal norm on random feasible transfers, retrograde included
# (ii) differential evolution from global boxes; (iii) best retrograde transfer
import numpy as np,opt
from scipy.optimize import differential_evolution as DE
rng=np.random.default_rng(11)
worst=9;wr=9;n=0
for k in range(400):
    e=1-10**rng.uniform(-4,0); e=max(e,.01); al=10**rng.uniform(-4,np.log10(np.pi)); a=e*np.sin(al/2); b=e*np.cos(al/2); x=np.sqrt(1-b*b)
    N=50000; sc=10**rng.uniform(-4,0,N)
    t1=np.where(rng.random(N)<.5,rng.uniform(-np.pi,np.pi,N),np.pi+sc*rng.normal(size=N)); t2=np.where(rng.random(N)<.5,rng.uniform(-np.pi,np.pi,N),np.pi+sc*rng.normal(size=N))
    h=np.where(rng.random(N)<.3,-1,1)*np.exp(rng.normal(0,1,N)*10**rng.uniform(-4,0,N))
    C=opt.cost((t1,t2,h),e,al); ok=C<900; n+=ok.sum()
    if not ok.any(): continue
    # unconditional form: C*(1+|L|/(x-a)) >= 2a
    worst=min(worst,(C[ok]*(1+1/np.abs(h[ok])/(x-a))/(2*a)).min())
    u1,u2=np.abs(np.sin(t1)),np.abs(np.sin(t2))
print("feasible samples",n,"min of C(1+|L|/(x-a))/(2a) =",worst,flush=True)
for e,ad in((.2,1),(.5,1),(.724,1),(119/131,1),(.95,5),(.9,45),(.99,1),(.99,60)):
    al=np.radians(ad); r=[]
    for sg,H in((1,(-.5,.9)),(-1,(-2,2))):
        s=DE(lambda z:float(opt.cost((z[0],z[1],sg*np.exp(z[2])),e,al)),[(0,2*np.pi),(-np.pi,np.pi),H],popsize=60,maxiter=1500,tol=1e-14,atol=1e-16,seed=5,polish=False); r.append(s)
    print(f"e={e:.4f} {ad} deg: ratio with DE optimum {min(opt.simple(e,al))/r[0].fun:.6f}, contacts {r[0].x[0]:.4f} {r[0].x[1]:.4f}; bound(9) {opt.bounds(e,al):.6f}; best retrograde cost {r[1].fun:.5f} vs prograde {r[0].fun:.6f}",flush=True)
