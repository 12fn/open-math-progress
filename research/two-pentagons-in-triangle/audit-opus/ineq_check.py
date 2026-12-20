# Dense independent check of inequality (1) of proof.md and of the reference-pentagon parameterisation.
import numpy as np
q=2*np.cos(np.pi/15)
br=lambda c: sum(ci*q**k for k,ci in enumerate(c))
a,b,c,D,T,r=[br(v) for v in ([-8,-11,2,3],[4,0,-1,0],[-7,-4,2,1],[15,8,-4,-2],[1,-6,-1,2],[-4,10,2,-3])]; K=br([-4,7,3,-1])/10
V=np.array([[(a,1-a,0),(b,1-2*b,b),(0,1-a,a),(c,0,1-c),(1-c,0,c)],
   [(1-a,a,0),(0,1-c,c),(0,c,1-c),(1-a,0,a),(1-2*b,b,b)],
   [(c,1-c,0),(0,a,1-a),(b,b,1-2*b),(a,0,1-a),(1-c,c,0)]])
V=np.concatenate([V,[np.roll(V[0],-1,axis=0)]])
print("D (max single side?)",D," K",K," T",T," r",r)
Tv=np.array([(1/np.sqrt(3),0),(-1/(2*np.sqrt(3)),.5),(-1/(2*np.sqrt(3)),-.5)])
def ref(s,z): return (1-z)*V[s]+z*V[s+1]
dd=lambda z: np.sqrt(1-(4-q*q)*z*(1-z))
def R(t): return np.where(t<=T,1+(r-1)*t/T, r+(0.55-r)*(t-T)/(1-T))
zs=np.linspace(0,1,2001); ts=np.linspace(0,1,2001)
worstA=worstB=1e9; angs=[]; regerr=0; wallerr=0
for s in range(3):
    for z in zs:
        F=ref(s,z); C=F@Tv
        sides=np.linalg.norm(np.roll(C,-1,0)-C,axis=1); dg=np.linalg.norm(np.roll(C,-2,0)-C,axis=1)
        regerr=max(regerr,np.ptp(sides),np.ptp(dg),abs(dg[0]/sides[0]-(1+5**.5)/2),abs(sides[0]-D*dd(z)))
        wallerr=max(wallerr,abs(F.min(0)).max(), abs(F.sum(1)-1).max(), -F.min())
        e=C[1]-C[0]; angs.append(np.degrees(np.arctan2(e[1],e[0]))%72)
        LA=F[:,2][:,None]+ts[None,:]*F[:,1][:,None]; P=LA.max(0)
        LB=F[:,0][:,None]+(1-ts)[None,:]*F[:,1][:,None]; Qv=LB.max(0)
        worstA=min(worstA,(P-(1+(dd(z)-K)*R(ts))).min()); worstB=min(worstB,(Qv-dd(z)*R(ts)).min())
print("regularity/side-formula max error",regerr," wall-touch(min coord per wall)/sum error",wallerr)
angs=np.sort(np.array(angs)); print("first-edge angle mod 72 coverage: max gap between sampled angles (deg)",np.diff(np.concatenate([angs,[angs[0]+72]])).max())
print("min slack of P >= 1+(d-K)R :",worstA,"   min slack of Q >= dR :",worstB)
# Also: brute-force exact optimum restricted to the barycentric model: for each (sA,zA,sB,zB,t), value = D*max x dA + y dB s.t. xP+yQ<=1, x,y<=1
best=0
zg=np.linspace(0,1,121); tg=np.linspace(0,1,241)
PQ={}
for s in range(3):
    for z in zg:
        F=ref(s,z); PQ[(s,z)]=( (F[:,2][:,None]+tg*F[:,1][:,None]).max(0), (F[:,0][:,None]+(1-tg)*F[:,1][:,None]).max(0), dd(z))
keys=list(PQ)
for kA in keys:
    PA,_,dA=PQ[kA]
    for kB in keys:
        _,QB,dB=PQ[kB]
        # LP in x,y on [0,1]^2 with xP+yQ<=1: vertices
        for (x,y) in [(1,(1-PA)/QB),((1-QB)/PA,1)]:
            pass
        x1=np.minimum(1,1/PA); y1=np.clip((1-PA*1)/QB,0,1)  # x=1 if PA<=1
        cand=[]
        v1=np.where(PA<=1, dA*1+dB*np.clip((1-PA)/QB,0,1), dA/PA)
        v2=np.where(QB<=1, dB*1+dA*np.clip((1-QB)/PA,0,1), dB/QB)
        best=max(best,D*v1.max(),D*v2.max())
print("barycentric-model grid optimum",best," claimed M",D*K, " excess",best-D*K)
