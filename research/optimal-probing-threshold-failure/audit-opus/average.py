"""Average-cost (alpha=1) check by relative value iteration. Numerical evidence only.
For every instance the age cap is varied; a reversal counts only if stable under the cap."""
import numpy as np, itertools, vi
def rel(P,p,TM,n=1500,**kw):
    # finite-horizon differences converge to the relative values; n steps of undiscounted VI
    return vi.solve(P,p,alpha=1.,TM=TM,iters=n,tol=0,**kw)
def best(P,p,TM,n,Tmax,**kw):
    J,W=rel(P,p,TM,n,**kw); m=len(p); r=(-9,)
    PP=[np.linalg.matrix_power(np.array(P,float),k) for k in range(TM+1)]
    for h in (0,1):
        sk,se,wa,pr=W[h]
        for e,T,i,j in itertools.product(range(sk.shape[0]),range(1,Tmax+1),range(m),range(m)):
            if p[i]<p[j]:
                g=min(sk[e,T-1,i]-se[e,T-1,i],se[e,T-1,j]-sk[e,T-1,j])
                if g<=r[0]: continue
                for k in range(1,T+1):
                    for c in range(m):
                        if min(PP[k][c,i],PP[k][c,j])>1e-4:
                            v=min(g,wa[e,T-1,k-1,c]-pr[e,T-1,k-1,c])
                            if v>r[0]: r=(v,e,T,'H%d'%(2-h),i,j,'tau',k,'c',c)
    return r
if __name__=='__main__':
    P3=[[.8,.2,0],[.1,.1,.8],[0,.1,.9]]; p3=[.4,.5,.9]; d=.01
    for TM in (30,45,60):
        print('age cap',TM)
        print('  three states, B=2, one unit per H1 slot, h12=h21=.3',best(P3,p3,TM,800,8,B=2,h12=.3,h21=.3))
        print('  three states, Section VI-C parameters',best(P3,p3,TM,800,8,B=9,h12=.3,h21=.3,arr=(.6,.4)))
        print('  two states, switching .01, B=2, h12=.04, h21=.1',best([[1-d,d],[d,1-d]],[.4,.9],TM,1500,8,B=2,h12=.04,h21=.1),flush=True)
