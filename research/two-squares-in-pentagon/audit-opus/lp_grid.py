# Global attack 1: for fixed orientations (thA, thB) and a separating normal n,
# the problem is an LP in (xA,yA,sA,xB,yB,sB,c). By SAT, n can be taken among the
# edge normals of the two squares (8 choices with sign). Grid over angles, then refine.
import numpy as np, itertools, time, sys
from scipy.optimize import linprog, minimize
d = 1/(2*np.tan(np.pi/5))
W = np.array([[np.cos(np.radians(a)), np.sin(np.radians(a))] for a in (-90,-18,54,126,198)])
M_claim = 1.395256456154985189290030080578

def wid(n, th):
    e1 = np.array([np.cos(th), np.sin(th)]); e2 = np.array([-np.sin(th), np.cos(th)])
    return 0.5*(abs(n@e1)+abs(n@e2))

def lp(thA, thB, n):
    # vars: xA yA sA xB yB sB c ; maximize sA+sB
    A=[]; b=[]
    for w in W:
        A.append([w[0],w[1],wid(w,thA),0,0,0,0]); b.append(d)
        A.append([0,0,0,w[0],w[1],wid(w,thB),0]); b.append(d)
    A.append([n[0],n[1],wid(n,thA),0,0,0,-1]); b.append(0)
    A.append([0,0,0,-n[0],-n[1],wid(n,thB),1]); b.append(0)
    res = linprog([0,0,-1,0,0,-1,0], A_ub=A, b_ub=b,
                  bounds=[(None,None)]*2+[(0,None)]+[(None,None)]*2+[(0,None)]+[(None,None)],
                  method='highs')
    return -res.fun if res.status==0 else -np.inf, res.x

def best(thA, thB):
    ns=[]
    for th in (thA,thB):
        for k in range(4):
            a=th+k*np.pi/2; ns.append(np.array([np.cos(a),np.sin(a)]))
    vals=[lp(thA,thB,n) for n in ns]
    i=int(np.argmax([v[0] for v in vals])); return vals[i][0], vals[i][1], i

def single():
    out=[]
    for th in np.linspace(0,np.pi/2,9001):
        A=[[w[0],w[1],wid(w,th)] for w in W]
        r=linprog([0,0,-1],A_ub=A,b_ub=[d]*5,bounds=[(None,None)]*2+[(0,None)],method='highs')
        out.append((-r.fun,th))
    v,th=max(out)
    f=lambda t: linprog([0,0,-1],A_ub=[[w[0],w[1],wid(w,t[0])] for w in W],b_ub=[d]*5,bounds=[(None,None)]*2+[(0,None)],method='highs').fun
    r=minimize(f,[th],method='Nelder-Mead',options=dict(xatol=1e-12,fatol=1e-15))
    return -r.fun, np.degrees(r.x[0])

t0=time.time()
s1,th1=single(); print(f"single square max side = {s1:.12f} at theta={th1:.6f} deg", flush=True)
step=float(sys.argv[1]) if len(sys.argv)>1 else 1.0
angs=np.radians(np.arange(0,90,step))
G=[]
for a in angs:
    for bb in angs:
        G.append((best(a,bb)[0],a,bb))
G.sort(reverse=True)
print(f"grid {len(angs)}^2 done in {time.time()-t0:.0f}s; top grid values:")
for v,a,bb in G[:8]: print(f"  {v:.12f}  thA={np.degrees(a):.2f} thB={np.degrees(bb):.2f}")
# Refine many distinct grid basins
seen=[]; refined=[]
for v,a,bb in G[:400]:
    if any(abs(a-x)<np.radians(3*step) and abs(bb-y)<np.radians(3*step) for x,y in seen): continue
    seen.append((a,bb))
    r=minimize(lambda t:-best(t[0],t[1])[0],[a,bb],method='Nelder-Mead',
               options=dict(xatol=1e-10,fatol=1e-14,maxiter=2000))
    refined.append((-r.fun,np.degrees(r.x[0])%90,np.degrees(r.x[1])%90))
    if len(seen)>=40: break
refined.sort(reverse=True)
print("refined local maxima (distinct basins):")
for v,a,bb in refined[:12]: print(f"  {v:.13f}  thA={a:.6f} thB={bb:.6f}")
vb=refined[0][0]
print(f"BEST LP-grid value = {vb:.13f}; claimed M = {M_claim:.13f}; best - M = {vb-M_claim:.3e}")
print(f"total time {time.time()-t0:.0f}s")
