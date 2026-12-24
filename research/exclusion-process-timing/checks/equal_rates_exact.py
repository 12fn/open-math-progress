"""Theorem 14, needed by the proof (exact). All mean rates 1, L = 2 to 5. H(w) = Hermitian part of (g_i (iw-A)^{-1} Q_j pi)_{ij}. Shows for all real w != 0 that H(w) <= 0 with
kernel spanned by (1,...,1). p(s) = det(s-A) and the adjugate come from the characteristic polynomial and the numbers g_i A^t Q_j pi. M(w) = -|p(iw)|^2 H(w)/w^2 has polynomial entries;
its leading minors, last row and column left out, are polynomials in W = w^2 and must be non-zero with non-negative coefficients."""
import sys
if not __debug__: raise SystemExit('do not run with -O: it switches the checks off')
if __name__=='__main__' and len(sys.argv)>1: raise SystemExit('unknown argument')
import itertools
from fractions import Fraction as F
from sympy import Poly,symbols,Rational,QQ,ZZ
from two_bonds_exact import solve
from sympy.polys.matrices import DomainMatrix
W=symbols('W')
def run(L):
    S=list(itertools.product((0,1),repeat=L));I={s:i for i,s in enumerate(S)};n=len(S);Q=[];e=[0]*n
    for k in range(L+1):
        M=[[0]*n for _ in S]
        for s in S:
            if (k==0 or s[k-1]) and (k==L or not s[k]):
                t=list(s)
                if k:t[k-1]=0
                if k<L:t[k]=1
                M[I[tuple(t)]][I[s]]+=1;M[I[s]][I[s]]-=1
                if k==0:e[I[s]]=1
        Q.append(M)
    A=[[sum(q[i][j] for q in Q) for j in range(n)] for i in range(n)]
    pi=[x[0] for x in solve([[F(y) for y in R] for R in A[:-1]]+[[F(1)]*n],[[F(0)]]*(n-1)+[[F(1)]])];J=sum(a*b for a,b in zip(e,pi))
    assert all(sum(a*b for a,b in zip(R,pi))==0 for R in A)
    AT=[[F(A[i][j]) for i in range(n)] for j in range(n)]
    h=[F(0)]+[x[0] for x in solve([R[1:] for R in AT[1:]],[[J-e[j]] for j in range(1,n)])]
    assert all(sum(h[i]*A[i][j] for i in range(n))+e[j]==J for j in range(n))
    g=[[sum(h[i]*Q[k][i][j] for i in range(n))+(e[j] if k==0 else 0) for j in range(n)] for k in range(L+1)]
    q=[[sum(a*b for a,b in zip(R,pi)) for R in Q[k]] for k in range(L+1)]
    # Markov parameters m_t[i][j]=g_i A^t q_j, characteristic polynomial by Faddeev-LeVerrier on integers
    DA=DomainMatrix([[ZZ(x) for x in R] for R in A],(n,n),ZZ);cp=[int(x) for x in DA.charpoly()] # s^n+...
    assert cp[0]==1 and cp[-1]==0
    mk=[];X=[list(map(F,x)) for x in q]
    for t in range(n):
        mk.append([[sum(a*b for a,b in zip(g[i],X[j])) for j in range(L+1)] for i in range(L+1)])
        X=[[sum(A[a][b]*x[b] for b in range(n) if A[a][b]) for a in range(n)] for x in X]
    # g adj(s-A) q = sum_{d} s^{d} sum_{t+..}: coefficient of s^{n-1-m} is sum_{t<=m} cp[m-t]*mk[t]
    num=[[[sum(cp[m-t]*mk[t][i][j] for t in range(m+1)) for m in range(n)] for j in range(L+1)] for i in range(L+1)]
    # polynomials at s=iw: store dict power-> (re,im)
    def at(co,deg): # co[m] coefficient of s^{deg-m}
        R=[F(0)]*(deg+1);Z=[F(0)]*(deg+1)
        for m,c in enumerate(co):
            d=deg-m;[lambda:R.__setitem__(d,F(c)),lambda:Z.__setitem__(d,F(c)),lambda:R.__setitem__(d,-F(c)),lambda:Z.__setitem__(d,-F(c))][d%4]()
        return R,Z
    def mul(a,b):
        o=[F(0)]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b):o[i+j]+=x*y
        return o
    add=lambda a,b,s=1:[(a[i] if i<len(a) else 0)+s*(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
    pr,pz=at(cp,n);N=[[at(num[i][j],n-1) for j in range(L+1)] for i in range(L+1)]
    # N*conj(p)
    B=[[(add(mul(N[i][j][0],pr),mul(N[i][j][1],pz)),add(mul(N[i][j][1],pr),mul(N[i][j][0],pz),-1)) for j in range(L+1)] for i in range(L+1)]
    H=[[([-x/2 for x in add(B[i][j][0],B[j][i][0])],[-x/2 for x in add(B[i][j][1],B[j][i][1],-1)]) for j in range(L+1)] for i in range(L+1)]
    for i in range(L+1):
        for c in (0,1):
            t=[F(0)]
            for j in range(L+1):t=add(t,H[i][j][c])
            assert not any(t),'(1,...,1) is not in the kernel'
    # factor out w^2 (p(0)=0) ; real parts even, imaginary parts odd in w
    for i in range(L+1):
        for j in range(L+1):
            a,b=H[i][j];assert not any(a[1::2]) and not any(b[0::2]) and a[0]==0 and b[1]==0
    P=lambda c:Poly([Rational(x.numerator,x.denominator) for x in c[::-1]],W,domain=QQ)
    a=[[P(H[i][j][0][2::2]) for j in range(L)] for i in range(L)];b=[[P(H[i][j][1][3::2]) for j in range(L)] for i in range(L)] # H/w^2=a+i w b
    # determinant over Q[W][x]/(x^2+W), x=iw
    x=symbols('x');out=[]
    for m in range(1,L+1):
        # evaluate/interpolate through division-free expansion
        def det(rows,cols):
            if not rows:return Poly(1,W,domain=QQ),Poly(0,W,domain=QQ)
            r=rows[0];sr,si=Poly(0,W,domain=QQ),Poly(0,W,domain=QQ)
            for t,c in enumerate(cols):
                u,v=memo(rows[1:],cols[:t]+cols[t+1:]);p_,q_=a[r][c],b[r][c];sg=(-1)**t
                sr+=sg*(p_*u-Poly(W,W,domain=QQ)*q_*v);si+=sg*(p_*v+q_*u)
            return sr,si
        M={}
        def memo(r,c):
            if (r,c) not in M:M[r,c]=det(r,c)
            return M[r,c]
        D,Z=memo(tuple(range(m)),tuple(range(m)));assert Z.is_zero,'a minor is not real'
        co=D.all_coeffs()
        assert min(co)>=0 and max(co)>0,'a leading minor has a negative coefficient'
        out.append(D.degree())
    print('%d sites, J = %s: leading minors of size 1 to %d are non-zero polynomials without a negative coefficient, degrees %s'%(L,J,L,out),flush=True);assert len(out)==L
if __name__=='__main__':
    for L in (2,3,4,5):run(L)
    print('CHECK PASSED')
