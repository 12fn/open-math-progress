"""Program 1 (finder). Monotone iteration q -> N_beta q in log scale, from q=+infinity downwards.
Second-order grid method with Richardson extrapolation. No delay equation is integrated here."""
import numpy as np, sys
def run(b, N=400, T=10, rounds=400):
    h=1.0/N; n=N*T; t=np.arange(n+1)*h
    # phi=-log v on [0,T]; phi=0 on [-1,0]
    phi=np.where(t>0,1e6*t,0.0)
    w=1.0
    for k in range(rounds):
        full=np.concatenate([np.zeros(N),phi])            # grid on [-1,T]
        L=-b*full                                          # log density
        # log of cell integrals, exact for log-linear density
        a=L[:-1]; c=L[1:]; d=np.maximum(a-c,0)
        g=np.where(d<1e-9,1-d/2,-np.expm1(-d)/np.where(d<1e-9,1,d))
        cell=a+np.log(h*g)
        # tail beyond T: log-linear continuation with last slope
        sl=max((L[-2]-L[-1])/h,1e-12); tail=L[-1]-np.log(sl)
        I=np.logaddexp.accumulate(np.concatenate([[tail],cell[::-1]]))[::-1]  # log int_{x}^{oo}
        new=I[0]-I[:n+1]
        wn=np.exp(-I[0]); done=abs(wn-w)<1e-15 and np.max(np.abs(new-phi)/(1+phi))<1e-13
        phi=new; w=wn
        if done: break
    return w,phi,k
if __name__=='__main__':
    P={}
    for b in (1.05,1.2,1.3,1.4,1.5,1.6,1.8,2,2.5,3,4,6,10):
        T=10 if b>=1.5 else 30
        T=min(T,int(np.log(1e5)/np.log(b)) if b>1.4 else 30)
        r=[run(b,N,T,3000) for N in (200,400,800)]
        g1=(4*r[1][0]-r[0][0])/3; g2=(4*r[2][0]-r[1][0])/3; g=g2+(g2-g1)/15
        e=b/(b+1)-g; print(f"beta {b}: g={g:.12f} (spread {abs(g2-g1):.1e}) rounds {r[2][2]} eps={e:.4e} eps*(b+1)^(b+3)={e*(b+1)**(b+3):.5f}")
        N=800; phi=r[2][1]; P[b]=phi
        for j in (max(T-3,1),T-2): print('   P(t) =phi/b^t, t=%d..: '%j,np.array2string(phi[j*N:(j+1)*N+1:N//5]/b**(j+np.arange(6)/5),precision=6))
