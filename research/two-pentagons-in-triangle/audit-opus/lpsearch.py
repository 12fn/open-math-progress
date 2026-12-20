# Independent numerical attack: for fixed pentagon rotations (th1, th2) and separating direction phi,
# max s1+s2 is an LP in (s1,s2,c1,c2,lam). Containment in triangle (0,0),(1,0),(1/2,sqrt3/2) is linear.
import numpy as np, sys, time
from scipy.optimize import linprog, minimize
from multiprocessing import Pool
S3=np.sqrt(3.0); RHO=1/(2*np.sin(np.pi/5))  # circumradius of unit-side pentagon
M=0.503951163145168169
# triangle as G p <= h : -y<=0 ; -(sqrt3 x - y)<=0 ; sqrt3 x + y <= sqrt3
G=np.array([[0,-1.0],[-S3,1.0],[S3,1.0]]); h=np.array([0,0,S3])
def offs(th): a=th+2*np.pi*np.arange(5)/5; return RHO*np.stack([np.cos(a),np.sin(a)],1)
def lp(th1,th2,phi):
    O1,O2=offs(th1),offs(th2); n=np.array([np.cos(phi),np.sin(phi)])
    # vars: s1,s2,c1x,c1y,c2x,c2y,lam
    A=[];b=[]
    for k,(O) in enumerate((O1,O2)):
        for v in O:
            for g,hh in zip(G,h):
                row=np.zeros(7); row[k]=g@v; row[2+2*k:4+2*k]=g; A.append(row); b.append(hh)
    for v in O1: row=np.zeros(7); row[0]=n@v; row[2:4]=n; row[6]=-1; A.append(row); b.append(0)
    for v in O2: row=np.zeros(7); row[1]=-(n@v); row[4:6]=-n; row[6]=1; A.append(row); b.append(0)
    res=linprog([-1,-1,0,0,0,0,0],A_ub=np.array(A),b_ub=np.array(b),bounds=[(0,None),(0,None)]+[(None,None)]*5,method='highs')
    return -res.fun if res.status==0 else 0.0
def sat(th1,th2):
    # separating line may be taken parallel to an edge of either pentagon: 20 candidate normals
    best=0;arg=None
    for base in (th1,th2):
        for j in range(5):
            for sgn in (0,np.pi):
                phi=base+2*np.pi*j/5+np.pi/5+sgn  # edge normal directions of a pentagon at rotation base
                v=lp(th1,th2,phi)
                if v>best: best,arg=v,phi
    return best,arg
def job(p): th1,th2=p; v,phi=sat(th1,th2); return (v,th1,th2,phi)
def rnd(seed):
    rng=np.random.default_rng(seed); out=[]
    for _ in range(2500):
        t1,t2,ph=rng.uniform(0,2*np.pi/5),rng.uniform(0,2*np.pi/5),rng.uniform(0,2*np.pi)
        out.append((lp(t1,t2,ph),t1,t2,ph))
    return max(out)
def ref(s):
    f=lambda x:-sat(x[0],x[1])[0]
    r=minimize(f,[s[1],s[2]],method='Nelder-Mead',options={'xatol':1e-10,'fatol':1e-14,'maxiter':400})
    return (-r.fun,r.x[0],r.x[1])
def ref3(seed):
    rng=np.random.default_rng(1000+seed); x0=[rng.uniform(0,1.2566),rng.uniform(0,1.2566),rng.uniform(0,6.2832)]
    r=minimize(lambda x:-lp(*x),x0,method='Nelder-Mead',options={'xatol':1e-10,'fatol':1e-14,'maxiter':600})
    return -r.fun
if __name__=="__main__":
    t0=time.time(); N=int(sys.argv[1]) if len(sys.argv)>1 else 72
    grid=[((i+0.37)*2*np.pi/5/N,(j+0.61)*2*np.pi/5/N) for i in range(N) for j in range(N)]
    with Pool(4) as pool:
        res=pool.map(job,grid,chunksize=16)
        res.sort(reverse=True)
        print("grid N=%d best %.15f at th1=%.4fdeg th2=%.4fdeg  (M=%.15f) time %.0fs"%(N,res[0][0],np.degrees(res[0][1]),np.degrees(res[0][2]),M,time.time()-t0),flush=True)
        # local refinement from top 40 distinct grid points, objective = SAT max over 20 normals
        starts=res[:20]+res[200:2000:90]
        refined=sorted(pool.map(ref,starts),reverse=True)
        for v,a,b2 in refined[:8]: print("refined %.15f  th1=%.6f th2=%.6f deg  excess over M: %.3e"%(v,np.degrees(a),np.degrees(b2),v-M),flush=True)
        # free-phi random LPs (no SAT assumption)
        rr=sorted(pool.map(rnd,range(40)),reverse=True)
        print("random free-phi LPs (100k): best %.15f excess %.3e"%(rr[0][0],rr[0][0]-M))
        # free 3-angle Nelder-Mead from many random starts
        r3=sorted(pool.map(ref3,range(200)),reverse=True)
        print("free 3-angle NM 200 starts: best %.15f excess %.3e ; top5 %s"%(r3[0],r3[0]-M,[round(x,12) for x in r3[:5]]))
    print("total time %.0fs"%(time.time()-t0))
