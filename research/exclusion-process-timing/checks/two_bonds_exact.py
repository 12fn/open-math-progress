"""Theorem 10, needed by the proof (exact fractions): four gains for small variations at three sites, one for each pair {0,1}, {1,2}, {0,2}, {0,3}.
Rates a_i(t) = r_i (1 + eps v_i cos wt).  J_per = J + c eps^2 + O(eps^3) with c = -(1/2) g_v A (w^2+A^2)^{-1} Q_v pi (Proposition 7).
Also, as a test: the exact c for entry and exit, L = 4, 5, against the limit formula for rare entries and exits."""
import sys
if not __debug__: raise SystemExit('do not run with -O: it switches the checks off')
if __name__=='__main__' and len(sys.argv)>1: raise SystemExit('unknown argument')
from fractions import Fraction as F
import itertools
def solve(M,B):
    n=len(M);M=[list(a)+list(b) for a,b in zip(M,B)]
    for c in range(n):
        p=next(i for i in range(c,n) if M[i][c]!=0);M[c],M[p]=M[p],M[c];x=M[c][c];M[c]=[y/x for y in M[c]]
        for i in range(n):
            if i!=c and M[i][c]!=0:
                f=M[i][c];M[i]=[y-f*z for y,z in zip(M[i],M[c])]
    return [r[n:] for r in M]
def coef(r,v,w):
    L=len(r)-1;S=list(itertools.product((0,1),repeat=L));I={s:i for i,s in enumerate(S)};n=len(S)
    r=[F(x) for x in r];v=[F(x) for x in v];w=F(w)
    Q=[[[F(0)]*n for _ in S] for _ in r];e=[F(0)]*n
    for s in S:
        for k in range(L+1):
            if (k==0 or s[k-1]) and (k==L or not s[k]):
                t=list(s)
                if k:t[k-1]=0
                if k<L:t[k]=1
                Q[k][I[tuple(t)]][I[s]]+=1;Q[k][I[s]][I[s]]-=1
                if k==0:e[I[s]]=F(1)
    A=[[sum(r[k]*Q[k][i][j] for k in range(L+1)) for j in range(n)] for i in range(n)]
    Qv=[[sum(r[k]*v[k]*Q[k][i][j] for k in range(L+1)) for j in range(n)] for i in range(n)]
    pi=[x[0] for x in solve(A[:-1]+[[F(1)]*n],[[F(0)]]*(n-1)+[[F(1)]])]
    assert min(pi)>0 and all(sum(a*b for a,b in zip(R,pi))==0 for R in A)
    J=sum(r[0]*a*b for a,b in zip(e,pi))
    # row h, h_0=0: hA+r_0 e = J 1
    AT=[[A[i][j] for i in range(n)] for j in range(n)]
    h=[F(0)]+[x[0] for x in solve([R[1:] for R in AT[1:]],[[J-r[0]*e[j]] for j in range(1,n)])]
    assert all(sum(h[i]*A[i][j] for i in range(n))+r[0]*e[j]==J for j in range(n))
    g=[sum(h[i]*Qv[i][j] for i in range(n))+r[0]*v[0]*e[j] for j in range(n)]
    q=[sum(a*b for a,b in zip(R,pi)) for R in Qv]
    A2=[[sum(A[i][k]*A[k][j] for k in range(n))+(w*w if i==j else 0) for j in range(n)] for i in range(n)]
    X=[x[0] for x in solve(A2,[[y] for y in q])]
    return J,-sum(g[i]*A[i][j]*X[j] for i in range(n) for j in range(n))/2
# varying bonds: rates r, relative amplitudes v, frequency w, the exact coefficient c
CASES={(0,1):(((F(1,3),14,F(1,3),1)),(7,4,0,0),12,F(33276678730629172299953457,27612918492781239407851925233)),
       (1,2):((F(9,2),F(5,4),75,1),(0,10,3,0),90,F(469468305771811112068302100663690025,113128156142722536659476692358078670112)),
       (0,2):((F(1,4),10,F(1,4),1),(3,0,-4,0),12,F(183184072587803704497,231601466741163870785897)),
       (0,3):((F(3,5),10**5,32,1),(2,0,0,-1),30,F(5502574161748248307968817059023271629710465782327000000000000,20839553791069681987850112041589528683425378307444136310985125369))}
if __name__=='__main__':
    for p,(r,v,w,want) in CASES.items():
        J,c=coef(r,v,w);print(p,'rates',[str(x) for x in r],'v',v,'w',w,'J',J,'c/J=%.4e'%float(c/J));assert c>0,'the coefficient of two varying bonds is not positive'
        print('   c =',c);assert c==want,'exact coefficient of two varying bonds'
    for L in (4,5):
        Lam=L*L;w=F(1,2);S0=F(L*(L-1),2);phi=1/((1-0.5j/Lam)**2*(1-0.5j)**(L-3));lim=(2*phi.imag/.5-2*float(S0)*Lam/(Lam**2+.25))/(L+1)**2/2
        for ep in (F(1,100),F(1,10**5)):
            J,c=coef((ep,Lam)+(1,)*(L-3)+(Lam,ep),(1,)+(0,)*(L-1)+(-1,),w);print('{0,%d}'%L,'eps',ep,'c/eps^2 = %.8f'%float(c/ep**2),'limit %.8f'%lim);assert c>0,'entry and exit: the coefficient is not positive'
        assert abs(float(c/ep**2)-lim)<1e-4,'the limit for rare entries and exits'
    print('CHECK PASSED')
