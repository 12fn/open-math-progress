"""Separate computation of the gains of pulses_ball.py, with 60 digits and from the definition: the pulses are applied to a probability vector until it repeats."""
import sys
if not __debug__: raise SystemExit('do not run with -O: it switches the checks off')
if __name__=='__main__' and len(sys.argv)>1: raise SystemExit('unknown argument')
import json,os
from mpmath import mp,mpf,exp
mp.dps=60
A=os.path.join(os.path.dirname(os.path.abspath(__file__)),'pulses.json')
def hops(L,b):
    o=[]
    for s in range(1<<L):            # bit i = site i+1 occupied
        if b==0:
            if not s&1: o.append((s,s|1))
        elif b==L:
            if s>>(L-1)&1: o.append((s,s^(1<<(L-1))))
        elif s>>(b-1)&1 and not s>>b&1: o.append((s,s^(3<<(b-1))))
    return o
WANT={4:'0.0022553830',5:'0.0032630691',6:'0.0038254183',7:'0.0038840178'}
D=json.load(open(A)); seen=[]
for Ls,pr in D.items():
    L=int(Ls)
    n=1<<L; H=[hops(L,b) for b in range(L+1)]
    U=[(b,1-exp(-mpf(m)/10**6)) for b,m in pr]
    p=[mpf(1)/n]*n
    for per in range(6000):
        q=p[:]; c=[mpf(0)]*(L+1)
        for b,u in U:
            for i,j in H[b]:
                d=u*q[i]; q[i]-=d; q[j]+=d; c[b]+=d
        e=max(abs(x-y) for x,y in zip(p,q)); p=q
        if e<mpf(10)**-45: break
    else: raise SystemExit('not converged')
    assert max(c)-min(c)<mpf(10)**-40
    M=[mpf(sum(m for b,m in pr if b==k))/10**6 for k in range(L+1)]
    # stationary law at the mean rates: elimination
    B=[[mpf(0)]*(n+1) for _ in range(n)]
    for b in range(L+1):
        for i,j in H[b]: B[i][i]-=M[b]; B[j][i]+=M[b]
    B[n-1]=[mpf(1)]*(n+1)
    for k in range(n):
        r=max(range(k,n),key=lambda r:abs(B[r][k])); B[k],B[r]=B[r],B[k]
        for r in range(k+1,n):
            f=B[r][k]/B[k][k]
            if f:
                Rk=B[k];Rr=B[r]
                for t in range(k,n+1): 
                    if Rk[t]: Rr[t]-=f*Rk[t]
    x=[mpf(0)]*n
    for k in range(n-1,-1,-1): x[k]=(B[k][n]-sum(B[k][t]*x[t] for t in range(k+1,n)))/B[k][k]
    J=[M[b]*sum(x[i] for i,_ in H[b]) for b in range(L+1)]
    assert max(J)-min(J)<mpf(10)**-40 and min(x)>0
    g=c[0]/J[0]-1; print('L',L,'pulses',len(pr),'periods',per+1,'gain',mp.nstr(g,14),flush=True)
    assert 0<g-mpf(WANT[L])<mpf('1e-10'),'the printed gain'; seen.append(L)
assert sorted(seen)==[4,5,6,7]; print('CHECK PASSED')
