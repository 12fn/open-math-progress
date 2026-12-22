"""Case II, n=3, decisions on a time grid (a restriction, so values are lower bounds that increase as dt falls).
State: x, and for the two hidden channels (last state y, steps since). Compares with the bound
G = 1-(1-g)min(c,g^2)/g^2 of EXTENSION.md and inspects the policy. Evidence only."""
import numpy as np, math, sys
def solve(a,c,dt,K,tol=1e-7):
    d=(1-a)/a;k=np.arange(K+1); P=np.concatenate([a-a*np.exp(-k*dt/a),a+(1-a)*np.exp(-k*dt/a)]); P[K]=P[2*K+1]=a
    m=2*(K+1); nx=np.concatenate([np.minimum(k+1,K),K+1+np.minimum(k+1,K)]); e=math.exp(-dt/a)
    up=a*(1-e);sg=a+(1-a)*e; r=(a*dt-a*a*(1-e), a*dt+(1-a)*a*(1-e)); z=(0,K+1)
    v=np.zeros((2,m,m)); p1=P[:,None]; p2=P[None,:]
    for it in range(10**6):
        N=v[:,nx][:,:,nx]; W=np.stack([r[0]+(1-up)*N[0]+up*N[1], r[1]+(1-sg)*N[0]+sg*N[1]]); U=W
        for _ in range(4):
            S1=np.stack([(1-p1)*U[0,z[x],:][None,:]+p1*U[1,z[x],:][None,:]-c for x in (0,1)])
            S2=np.stack([(1-p2)*U[0,:,z[x]][:,None]+p2*U[1,:,z[x]][:,None]-c for x in (0,1)])
            U=np.maximum(W,np.maximum(S1,S2))
        df=U-v
        if df.max()-df.min()<tol*dt: break
        v=U-U[0,0,0]
    return (df.max()+df.min())/2/dt,P,W,S1,S2
if __name__=="__main__":
    from formulas_check import root,rho
    for a in (.4,.7):
        for s in (.1,.5,.9,1.1):
            c=s*a*a; G=1-(1-a)*min(c,a*a)/a/a
            g=[]
            for dt in (a/8,a/16):
                val,P,W,S1,S2=solve(a,c,dt,int(9*a/dt)); g.append(val)
            leave=(np.maximum(S1,S2)[1]-W[1]).max()
            pa=P[:,None]>P[None,:]+1e-12; wrong=(S2[0]>S1[0]+1e-6)&(S2[0]>W[0]+1e-6)&pa   # 1e-7-size ties near p=a come from truncating the belief orbit
            sw=np.maximum(S1,S2)[0]>W[0]+1e-12
            # threshold on the larger belief as the smaller varies (hidden channels last seen bad)
            K=len(P)//2-1; th=[]
            for j in (0,K//8,K//4):
                i=[i for i in range(j,K+1) if sw[i,j]]; th.append(round(float(P[i[0]]),4) if i else None)
            v2=rho(a,root(a,c)) if s<1 else a
            print(f"g={a} c/g2={s}: 2-chan {v2:.5f}  3-chan grid {g[0]:.5f} {g[1]:.5f} extrap {2*g[1]-g[0]:.5f}  bound {G:.5f} | best gain leaving good/c {leave/c:.3f}; picks lower belief: {bool(wrong.any())}; max-belief thresholds as other varies {th}")
