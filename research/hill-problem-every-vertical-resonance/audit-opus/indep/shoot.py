from hk import *
import sys
# allowed components at P/C for reverser 1,3
fix={('P',1):(0,3),('P',3):(1,2),('C',1):(1,2),('C',3):(0,3)}
bad={k:tuple(sorted({0,1,2,3}-set(v))) for k,v in fix.items()}
table={'odd':[(('P',1),('C',1)),(('P',3),('C',3))],2:[(('P',1),('C',3)),(('P',3),('C',1))],0:[(('P',1),('P',3)),(('C',1),('C',3))]}
def rows(q): return table['odd'] if q%2 else table[q%4]
def dpass(q): return q if q%2 else q//2   # half transfers
def find_e(idx,u,e0,e1):
    f=lambda e:np.arccos(modes(e)[idx][0])/(2*pi)-u
    a,b=L(e0),L(e1);fa,fb=f(a),f(b);assert fa*fb<0,(fa,fb)
    for _ in range(8):
        m=(a+b)/2;fm=f(m)
        if fm*fa>0:a,fa=m,fm
        else:b,fb=m,fm
    for _ in range(8):
        c=b-fb*(b-a)/(fb-fa);a,fa=b,fb;b=c;fb=f(b)
        if abs(b-a)<1e-26 or fb==fa:break
    return b
def shoot(q,entry,s,e,k,tol=1e-26,verbose=False,free='e',amp=0):
    """s = first allowed coordinate, unknown (second coordinate/s, e)"""
    src,dst=entry; i,j=fix[src]; bi=bad[dst]; n=dpass(q)
    def res(k,e):
        X=np.zeros(4,dtype=L);X[i]=s;X[j]=s*k
        Y=half(e,X,n,src[0]);return np.array([Y[bi[0]],Y[bi[1]]])/s
    for it in range(25):
        r=res(k,e);d=L(10)**-11
        if verbose:print(it,float(k),float(e),r.astype(float))
        J=np.array([(res(k+d,e)-res(k-d,e))/(2*d),(res(k,e+d)-res(k,e-d))/(2*d)]).T
        dx=solve(J,r); 
        k-=dx[0];e-=dx[1]
        if max(abs(dx))<tol:break
    return k,e,float(max(abs(res(k,e))))
def srcline(e,idx,src):
    md=modes(e)[idx]
    if src==('P',1): X=md[1]
    elif src==('P',3): X=md[2]
    else:
        t=np.arccos(md[0])/2
        # C1 at phase -theta/2, C3 at pi/2-theta/2 (as P-hit phases), mapped by F
        ph=-t if src[1]==1 else pi/2-t
        F=FM(e)[0];X=F@(md[1]*np.cos(ph)+md[2]*np.sin(ph))
    i,j=fix[src]
    assert max(abs(X[list(bad[src])]))<1e-15*max(abs(X)),X
    return X[j]/X[i]
def physical(e,y):
    """KS state -> physical position and velocity"""
    a=complex;ar,ai,br,bi,vr,vi,cr,ci=y[:8]
    x=2*(ar*br+ai*bi);yy=2*(ar*bi-ai*br);z=ar*ar+ai*ai-br*br-bi*bi;r=ar*ar+ai*ai+br*br+bi*bi
    # p = DQ w/(2r)
    px=(vr*br+vi*bi+ar*cr+ai*ci)/r
    py=(vr*bi-vi*br+ar*ci-ai*cr)/r
    pz=(ar*vr+ai*vi-br*cr-bi*ci)/r
    return np.array([x,yy,z,px+yy,py-x,pz],dtype=L)
def orbit(e,k,s,src,q):
    i,j=fix[src];X=np.zeros(4,dtype=L);X[i]=s;X[j]=s*k
    y0,out=run(e,X,2*q,src[0]);return X,y0,out
def symmetry_checks(e,k,s,entry,q,verbose=True):
    src,dst=entry;X,y0,out=orbit(e,k,s,src,q)
    p0=physical(e,y0);pT=physical(e,out[-1]);T=out[-1][8]
    allp=[p0]+[physical(e,o) for o in out]
    clos=float(max(abs(pT-p0)))
    # least period: distance of earlier same-section returns, normalised by s
    earlier=min(float(np.sqrt(sum((proj(e,out[2*m-1],src[0])-X)**2))/abs(s)) for m in range(1,q)) if q>1 else 0
    n=dpass(q);pe=allp[n];frac=float(out[n-1][8]/T)
    # normal crossings: plane 1: y=0, vx=vz=0 ; plane 3: x=0, vy=vz=0
    def cross(p,pl): return ([float(p[1]),float(p[3]),float(p[5])],float(p[4])) if pl==1 else ([float(p[0]),float(p[4]),float(p[5])],float(p[3]))
    c0,c1=cross(p0,src[1]),cross(pe,dst[1])
    # which plane reflections/Z preserve the trace: compare P-hit sets
    Ph=np.array([p for m,p in enumerate(allp[:-1]) if (m%2==0)==(src[0]=='P')])[:, :3].astype(float)
    def inv(S):
        im=Ph*np.array(S); return max(min(np.linalg.norm(a-b) for b in Ph) for a in im)/(abs(float(s)))
    sy=dict(R1=inv((1,-1,1)),R3=inv((-1,1,1)),Z=inv((-1,-1,1)))
    pts=np.array(allp)[:,:3].astype(float);sc=pts-pts.mean(0);sv=np.linalg.svd(sc/np.array([abs(float(s)),abs(float(s)),1]),compute_uv=False)
    rmin=min(float(np.sqrt(sum(p[:3]**2))) for p in allp)
    return dict(T_over_q=float(T/q),closure=clos,earlier=earlier,frac=frac,start=c0,end=c1,sym={a:float('%.2g'%b) for a,b in sy.items()},sv=sv,rmin=rmin)
