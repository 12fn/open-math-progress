"""Float: does the optimal policy itself visit the reversal states of enclose.py A and B, starting from full battery and age 1?"""
import numpy as np, vi
P=np.array([[.8,.2,0],[.1,.1,.8],[0,.1,.9]]); p=[.4,.5,.9]; B=9; arr=[.6,.4]
hop=[[.7,.3],[.3,.7]]
def go(a,target,cap):
    J,W=vi.solve(P,p,B=B,alpha=a,h12=.3,h21=.3,arr=arr,TM=cap,iters=400,tol=1e-9)
    Pk=[np.eye(3)]; [Pk.append(Pk[-1]@P) for _ in range(cap+2)]
    mu={(9,1,1,c,1):1/3 for c in range(3)}; tot=0; first=None
    for t in range(400):
        new={}
        def put(E,T,k,c,h,q):
            for n in ((0,1) if h else (0,)):
                for z in (0,1):
                    w=q*(arr[n] if h else 1)*hop[h][z]; s=(min(E+n,B),T,k,c,z); new[s]=new.get(s,0)+w
        for (E,T,k,c,h),q in mu.items():
            if q<1e-15 or T>cap-2: continue
            if E>=2 and W[h][3][E-2,T-1,k-1,c]<W[h][2][E-2,T-1,k-1,c]:
                for j in range(3):
                    r=q*Pk[k][c,j]
                    if r==0: continue
                    if W[h][1][E-2,T-1,j]<W[h][0][E-2,T-1,j]: put(E-2,1,1,j,h,r*p[j]); put(E-2,T+1,1,j,h,r*(1-p[j]))
                    else: put(E-1,T+1,1,j,h,r)
            else: put(E,T+1,k+1,c,h,q)
        mu=new; v=mu.get(target,0)
        if v>0 and first is None: first=t+1
    print('alpha',a,'state',target,'first reached at slot',first,'long-run frequency per slot %.2e'%v,' total mass kept %.6f'%sum(mu.values()))
    R=[(e+2,T+1,2-h) for h in (0,1) for e in range(B-1) for T in range(20) if W[h][1][e,T,0]<W[h][0][e,T,0]-1e-6 and W[h][0][e,T,1]<W[h][1][e,T,1]-1e-6]
    f=sum(q for (E,T,k,c,h),q in mu.items() if (E,T,2-h) in R and E>=2 and W[h][3][E-2,T-1,k-1,c]<W[h][2][E-2,T-1,k-1,c])
    print('   reversal (E,T,H index):',R,'\n   long-run fraction of slots with a probe at such a state %.4f'%f)
    top=[]
    for (E,T,k,c,h),q in mu.items():
        if (E,T,2-h) in R and W[h][3][E-2,T-1,k-1,c]<W[h][2][E-2,T-1,k-1,c]:
            g=min(W[h][2][E-2,T-1,k-1,c]-W[h][3][E-2,T-1,k-1,c],W[h][0][E-2,T-1,0]-W[h][1][E-2,T-1,0],W[h][1][E-2,T-1,1]-W[h][0][E-2,T-1,1]); top.append((q*Pk[k][c,0]*Pk[k][c,1]>0 and q,(E,T,k,'xyg'[c],'H%d'%(2-h)),round(float(g),3),'P(x),P(y)=%.3f,%.3f'%(Pk[k][c,0],Pk[k][c,1])))
    for r in sorted(top,reverse=True)[:8]: print('    freq %.2e'%r[0],*r[1:])
go(.8,(3,4,4,1,0),70); go(.9,(3,6,6,2,0),90)
