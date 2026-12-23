# independent: orbit found from a forward simulation at r=1000, continued by shooting; Taylor-series integrator, 40 digits
import numpy as np, json
from scipy.integrate import solve_ivp
import mpmath as mp
mp.mp.dps=40
S,B=10.0,8/3
def f(t,u,e): a,b,c=u[:3]; return [S*(b-e*a),(1+e*e)*a-e*b-a*c,a*b-B*e*c]
e0=1/np.sqrt(999.)
s=solve_ivp(f,[0,600],[1,.3,.5],args=(e0,),rtol=1e-11,atol=1e-12)
ev=lambda t,u,e:u[0]
s=solve_ivp(f,[0,40],s.y[:,-1],args=(e0,),rtol=1e-12,atol=1e-13,events=ev)
te=s.t_events[0]; ye=s.y_events[0]; print('r=1000 attractor half periods',np.diff(te)[:4]); i=[k for k in range(len(te)) if ye[k][1]>0][0]
g=[ye[i][1],ye[i][2],te[i+1]-te[i]]
N=30
def step(u,e,h,q):
    # Taylor coefficients of a,b,c and running integral of a^2 c
    a,b,c=[[x] for x in u]; aa=[]; g=[]
    for n in range(N):
        ac=mp.fdot((a[k],c[n-k]) for k in range(n+1)); ab=mp.fdot((a[k],b[n-k]) for k in range(n+1))
        aa.append(mp.fdot((a[k],a[n-k]) for k in range(n+1))); g.append(mp.fdot((aa[k],c[n-k]) for k in range(n+1)))
        a.append(10*(b[n]-e*a[n])/(n+1)); b.append(((1+e*e)*a[n]-e*b[n]-ac)/(n+1)); c.append((ab-mp.mpf(8)/3*e*c[n])/(n+1))
    pe=lambda p:mp.polyval(p[::-1],h)
    return [pe(a),pe(b),pe(c)], q+h*mp.polyval([g[n]/(n+1) for n in range(N)][::-1],h)
def flow(u,e,T,M=60):
    h=T/M; q=mp.mpf(0)
    for _ in range(M): u,q=step(u,e,h,q)
    return u,q
def newton(g,e,it=8):
    g=mp.matrix(g)
    for _ in range(it):
        F=lambda g:(lambda w:mp.matrix([w[0],w[1]+g[0],w[2]-g[1]]))(flow([mp.mpf(0),g[0],g[1]],e,g[2])[0])
        F0=F(g); J=mp.matrix(3,3); d=mp.mpf(10)**-18
        for j in range(3):
            h=g.copy(); h[j]+=d; c=(F(h)-F0)/d
            for i in range(3): J[i,j]=c[i]
        dx=mp.lu_solve(J,-F0); g=g+dx
        if mp.norm(dx)<mp.mpf(10)**-26: break
    return g,mp.norm(F0)
def mult(g,e):
    d=mp.mpf(10)**-18; u=[mp.mpf(0),g[0],g[1]]; b,_=flow(u,e,g[2]); J=np.zeros((3,3))
    for j in range(3):
        v=list(u); v[j]+=d; w,_=flow(v,e,g[2])
        for i in range(3): J[i,j]=float((w[i]-b[i])/d)
    return np.linalg.eigvals(np.diag([-1,-1,1])@J)
def N_(g,e): return flow([mp.mpf(0),g[0],g[1]],e,g[2])[1]/g[2]*3/8
out={}
for r in ['1000','400','200','100','70','50','40','37','36','35.9','35.88','35.8683','35.868206','35.8645','35.5','28']:
    e=1/mp.sqrt(mp.mpf(r)-1); g,res=newton(g,e)
    a=mp.sqrt(10)  # scaling only for w
    print(r,'halfperiod',mp.nstr(g[2],20),'w',mp.nstr(mp.pi/g[2],16),'N',mp.nstr(N_(g,e),20),'res',mp.nstr(res,3),'half-map mult',np.round(mult(g,e),5),flush=True); out[r]=[str(x) for x in g]
json.dump(out,open('shoot.json','w'))
