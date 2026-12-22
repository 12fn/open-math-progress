"""INDEPENDENT blind census: shoot in colatitude theta with DOP853 from the equator (land) and
from the pole (ocean), and intersect the two coast curves (T, dT/dtheta) at theta=3pi/8.
No series, no Green functions, no use of the claimant's code or profiles. Writes seeds."""
import sys, json, numpy as np
from multiprocessing import Pool
from scipy.integrate import solve_ivp
A,B=203.,2.09; D=.208*B; pi=np.pi; TC=3*pi/8
s=lambda t:.523+.716*np.cos(t-pi/2)**2
def leg(t0,t1,y,albw,albi,thr,Q,warm,sm):
    """integrate, switching at thr; returns final y, crossing list"""
    X=[]; t=t0; d=np.sign(t1-t0)
    while True:
        a=albw if warm else albi
        def f(t,y):
            al=a if sm is None else albw+(albi-albw)/2*(1-np.tanh((y[0]-thr)*sm))
            return [y[1],(B*y[0]+A-Q*s(t)*(1-al))/D-y[1]*np.cos(t)/np.sin(t)]
        ev=lambda t,y:y[0]-thr
        ev.terminal=sm is None; ev.direction=-1 if warm else 1
        r=solve_ivp(f,(t,t1),y,method='DOP853',rtol=1e-11,atol=1e-12,events=ev,max_step=.05)
        y=r.y[:,-1]
        if sm is not None: return y,[0]*int(np.sum(np.diff(np.sign(r.y[0]-thr))!=0))
        if r.status!=1: return y,X
        t=r.t[-1]; X.append(t); warm=not warm; y=[thr,y[1]]
        if len(X)>400: return y,X
def land(T0,Q,sm=None): return leg(pi/2,TC,[T0,0.],.3,.6,-1.,Q,T0>-1,sm)
def ocean(Tp,Q,sm=None):
    a=.06 if Tp>-10 else .6
    if sm is not None: a=.06+.27*(1-np.tanh((Tp+10)*sm))
    e=1e-3; g=(B*Tp+A-Q*.523*(1-a))/D    # T''+cot T' = g + ..., T = Tp + g e^2/4 + O(e^4)
    c4=(B*g/4/D - Q*.716*(1-a)/D + g/6*1.0)/16*1.0  # from T''+T'(1/t - t/3)
    y=[Tp+g*e*e/4+c4*e**4, g*e/2+4*c4*e**3]
    return leg(e,TC,y,.06,.6,-10.,Q,(Tp>-10 if sm is None and abs(Tp+10)>1e-3 else y[0]>-10),sm)
def L(a): y,X=land(*a); return y[0],y[1],len(X)
def O(a): y,X=ocean(*a); return y[0],y[1],len(X)
def grids(fine=1):
    u=np.arange(0,int(1200*fine)+1)
    dl=[]
    for sg in (1,-1):
        z=np.concatenate([np.geomspace(60 if sg>0 else 45,.12,int(700*fine)), .1/(1+np.arange(0,int(2400*fine))/(80*fine))**2])
        dl.append(-1+sg*z)
    Tp=np.unique(np.concatenate([np.linspace(-60,30,int(3000*fine)),-10+np.geomspace(1e-5,2,int(400*fine)),-10-np.geomspace(1e-5,2,int(400*fine))]))
    return dl,Tp
def inter(P,R):
    """segment intersections of polylines P,R in the plane -> list (i,frac,j,frac)"""
    out=[]; a=R[:-1]; b=R[1:]-R[:-1]
    for i in range(len(P)-1):
        p=P[i]; q=P[i+1]-p; den=q[0]*b[:,1]-q[1]*b[:,0]
        with np.errstate(all='ignore'):
            w=a-p; t=(w[:,0]*b[:,1]-w[:,1]*b[:,0])/den; u=(w[:,0]*q[1]-w[:,1]*q[0])/den
        for j in np.where((t>=0)&(t<1)&(u>=0)&(u<1))[0]: out.append((i,t[j],int(j),u[j]))
    return out
def census(Q,sm=None,fine=1,show=True):
    dl,Tp=grids(fine)
    with Pool(4) as p:
        o=np.array(p.map(O,[(t,Q,sm) for t in Tp],chunksize=50)); ls=[np.array(p.map(L,[(t,Q,sm) for t in d],chunksize=50)) for d in dl]
    res=[]
    if sm is not None: groups=[(np.concatenate([dl[1],dl[0][::-1]]),np.concatenate([ls[1],ls[0][::-1]]))]
    else: groups=list(zip(dl,ls))
    # step albedo: split ocean curve at Tp=-10 (map is discontinuous in the first crossing there)
    os_=[(Tp,o)] if sm is not None else [(Tp[Tp<-10],o[Tp<-10]),(Tp[Tp>-10],o[Tp>-10])]
    for d,l in groups:
        for tp,oo in os_:
            good=np.abs(oo[:,0])<200
            for i,t,j,u in inter(l[:,:2],oo[:,:2]):
                if not(good[j] and good[j+1]): continue
                res.append((d[i]+t*(d[i+1]-d[i]),tp[j]+u*(tp[j+1]-tp[j]),int(l[i+1,2]),int(oo[j+1,2])))
    res.sort()
    if show:
        print(f'Q={Q} smoothing={sm} fine={fine}: {len(res)} symmetric solutions')
    return res
if __name__=='__main__':
    Q=float(sys.argv[1]); sm=None if sys.argv[2]=='step' else float(sys.argv[2]); fine=float(sys.argv[3])
    r=census(Q,sm,fine)
    for x in r: print('  T_eq %.8f  T_pole %.6f  land crossings %d  sea crossings %d'%x)
    if len(sys.argv)>4: json.dump(r,open(sys.argv[4],'w'))
