"""Exact rational second-order certificate, L=3. Rates r+eps*v*cos(w t): J_per=J+eps^2*c+O(eps^3), c=(1/2) Re g_v (iw-A)^{-1} Q_v pi.
Also the fast coefficient -g_v A Q_v pi, and the vanishing of the 1/w term (L=1..4) and of c's sign for L=2 samples."""
import sys
if not __debug__:raise SystemExit('do not run with -O: it switches the checks off')
if len(sys.argv)>1 and __name__=='__main__':raise SystemExit('unknown argument')
from fractions import Fraction as F
import itertools,random
def Qs(L):
    N=2**L;o=[]
    for k in range(L+1):
        M=[[0]*N for _ in range(N)]
        for s in range(N):
            x=[s>>i&1 for i in range(L)]
            if k==0 and not x[0]:t=s+1
            elif k==L and x[-1]:t=s-(1<<(L-1))
            elif 0<k<L and x[k-1] and not x[k]:t=s+(1<<(k-1))
            else:continue
            M[t][s]+=1;M[s][s]-=1
        o.append(M)
    return o
def solve(M,b):
    n=len(b);M=[r[:]+[x] for r,x in zip(M,b)]
    for c in range(n):
        p=next(i for i in range(c,n) if M[i][c]);M[c],M[p]=M[p],M[c];q=M[c][c];M[c]=[x/q for x in M[c]]
        for i in range(n):
            if i!=c and M[i][c]:
                q=M[i][c];M[i]=[x-q*y if y else x for x,y in zip(M[i],M[c])]
    return [r[-1] for r in M]
mv=lambda A,x:[sum(a*y for a,y in zip(r,x) if a) for r in A]
vm=lambda x,A:mv(list(zip(*A)),x)
dot=lambda x,y:sum(a*b for a,b in zip(x,y))
def setup(L,r):
    Q=Qs(L);N=2**L;A=[[sum(F(r[k])*Q[k][i][j] for k in range(L+1)) for j in range(N)] for i in range(N)]
    pi=solve(A[:-1]+[[F(1)]*N],[F(0)]*(N-1)+[F(1)]);assert mv(A,pi)==[0]*N
    e=[1-(s&1) for s in range(N)];J=r[0]*dot(e,pi)
    At=[list(x) for x in zip(*A)];At[-1]=[F(1)]+[F(0)]*(N-1)                      # h_0=0
    h=solve(At,[J-r[0]*e[j] for j in range(N-1)]+[F(0)]);assert all(x+r[0]*y==J for x,y in zip(vm(h,A),e))
    g=[vm(h,Q[k]) for k in range(L+1)];g[0]=[x+y for x,y in zip(g[0],e)];return Q,A,pi,J,g
def comb(v,X):return [sum(F(a)*x[i] for a,x in zip(v,X)) for i in range(len(X[0]))]
def second(S,v,w):
    Q,A,pi,J,g=S;N=len(pi);q=comb(v,[mv(k,pi) for k in Q]);gv=comb(v,g)
    A2=[[sum(A[i][k]*A[k][j] for k in range(N))+(w*w if i==j else 0) for j in range(N)] for i in range(N)]
    y=solve(A2,mv(A,q));return -dot(gv,y)/2                                        # Re (iw-A)^{-1}=-A(w^2+A^2)^{-1}
def main():
    S=setup(3,(F(1),F(20),F(1),F(2)));v=(1,0,-1,0);c=second(S,v,F(50));f=-dot(comb(v,S[4]),mv(S[1],comb(v,[mv(k,S[2]) for k in S[0]])))
    print('J',S[3],'c(w=50)=%.6e'%float(c),'exact numerator>0:',c.numerator>0,' fast coefficient',f,float(f));assert S[3]==F(1780,3159) and c==F(109371647402827073610700,1040974100520949176109849737) and f==F(586400,767637),'exact coefficients'
    print('exact c =',c,' rounded %.4fe-4'%float(c*10**4))
    random.seed(1);cnt=neg=0
    for L in (1,2,3,4):
        for _ in range(4):
            r=[F(random.randint(1,30),random.randint(1,9)) for _ in range(L+1)];Q,A,pi,J,g=setup(L,r)
            G=[[dot(g[i],mv(Q[j],pi)) for j in range(L+1)] for i in range(L+1)]
            assert all(G[i][j]==G[j][i] for i in range(L+1) for j in range(L+1));cnt+=1
            if L<=2:
                for _ in range(10):assert second((Q,A,pi,J,g),[random.randint(-9,9) for _ in range(L+1)],F(random.randint(1,40),7))<=0;neg+=1
    assert cnt==16 and neg==80
    print('G symmetric exactly in',cnt,'cases; L<=2 samples never positive');print('CHECK PASSED')
if __name__=='__main__':main()
