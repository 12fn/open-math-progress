# Section 1.2: build the extended derivative with an actual fixed convex extension operator; test (51)-(53),(83), overlap and (87)-type bound
import numpy as np
rng=np.random.default_rng(1); out=[];worst_res=[];rate=[]
for trial in range(40):
    h=10**rng.uniform(-6,-3); n1=rng.integers(3,30); bw=h*rng.uniform(1,4)
    A=np.concatenate([1+bw*(np.arange(n1)-n1/2+.3*rng.uniform(-1,1,n1)),-1+bw*(np.arange(n1)-n1/2+.3*rng.uniform(-1,1,n1))])
    nu=bw*np.concatenate([rng.uniform(.2,1,n1),rng.uniform(.2,1,n1)])*.5    # density-type masses near both centres
    lam=nu/(1+A*A)**1.5; l0=1-lam.sum(); beta=lam.sum(); k=1-beta
    def V(z,w): return k/2*(z*w-1)+beta*((z-w)/2j-1)+l0*(.5+(3*z*z+2*z*w+3*w*w)/8)+(nu/(np.sqrt(z-A)*np.sqrt(w-A))).sum()-(lam*(1+A*A+A*(z+w)/2)).sum()
    def F1(z,w): return k*w-1j*beta+l0*(3*z+w)/2-(nu*(z-A)**-1.5*(w-A)**-.5+lam*A).sum()
    def F1z(z,w): return 1.5*l0+1.5*(nu*(z-A)**-2.5*(w-A)**-.5).sum()
    def Lz(z,w): d=np.sqrt(z-w); return d*F1(z,w)/2+V(z,w)/(2*d)
    def Lzz(z,w): d=np.sqrt(z-w); return d*F1z(z,w)/2+F1(z,w)/(2*d)-V(z,w)/(4*d**3)
    c0=np.sqrt(2+0j)/2*(1.5*k+1j*beta/2)
    # opposite set: points at depth >= h, plus a reference point
    E=np.concatenate([-1+rng.uniform(-1,1,6)*bw*n1/2-1j*h*10**rng.uniform(0.3,1.5,6),[-1-.05j]])
    sep=min(abs(E[i]-E[j]) for i in range(7) for j in range(i))
    def wt(w): # fixed smooth convex weights reproducing node values
        q=abs(w-E)**2; i=q.argmin()
        if q[i]<1e-30: r=np.zeros(7);r[i]=1;return r
        r=(q[i]/q)**2; return r/r.sum()
    def A_(z,w): return c0*w+wt(w)@np.array([Lz(z,e)-c0*e for e in E])
    def Az(z,w): return wt(w)@np.array([Lzz(z,e) for e in E])
    def fix(z,w=-1+0j):
        r=[]
        for _ in range(400):
            nw=w-A_(z,w)/c0; r.append(abs(nw-w)); w=nw
            if r[-1]<1e-15: break
        res=min(r[-20:]); worst_res.append(max(r[-20:]) if len(r)==400 else r[-1])
        rate.append(max([r[i+1]/r[i] for i in range(len(r)-1) if r[i]>1e-11] or [0]))
        return w,worst_res[-1]<1e-11
    for _ in range(4):
        z=1+rng.uniform(-1,1)*bw*n1/2+1j*h*10**rng.uniform(.3,1.5);t=h+z.imag
        f,ok=fix(z);g,ok2=fix(z,-3+2j)
        if not(ok and ok2): out.append((0,0,0,0,1));continue
        dv=Az(z,f);r83=max(abs(dv-Lzz(z,e))/abs(Lz(z,e)) for e in E)*t**.5
        r52=max(abs(f-e)/abs(Lz(z,e)) for e in E)
        s=1e-4*t; D=lambda q:(lambda r:Az(q,r[0]))(fix(q,f)); db=((D(z+s)-D(z-s))+1j*(D(z+1j*s)-D(z-1j*s)))/(4*s)
        out.append((abs(f-g)/abs(f),r83,r52,abs(db)*t**.5/abs(dv),0))
o=np.array(out);print('samples',len(o),'non-convergent',int(o[:,4].sum()));o=o[o[:,4]==0]
print('two starts same zero, max rel diff',o[:,0].max());print('(83) const max',o[:,1].max(),' (52) const max',o[:,2].max(),' (53) const max',o[:,3].max())

print('final residual of iteration: max over all solves',max(worst_res),'; solves stuck above 1e-15:',sum(x>1e-15 for x in worst_res),'of',len(worst_res))
print('observed contraction factor: median',np.median(rate),'max',max(rate))
