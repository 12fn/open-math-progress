"""Douglas-Rachford search for a positive semidefinite Gram matrix."""
from fractions import Fraction as Q
from math import copysign, hypot
from gram import gram

def project(A):
    """Clip negative eigenvalues in place via symmetric Jacobi sweeps."""
    n=len(A)
    R=[r[:] for r in A]
    V=[[float(i==j) for j in range(n)] for i in range(n)]
    for l in range(20):
        mx=0
        for i in range(n):
            for j in range(i):
                a=R[i][j]
                if abs(a)<1e-14:continue
                mx=max(mx,abs(a))
                t=(R[i][i]-R[j][j])/(2*a)
                s=copysign(1,t)/(abs(t)+hypot(t,1))
                c=1/hypot(s,1)
                s*=c
                for u in R+V:
                    u[i],u[j]=c*u[i]+s*u[j],-s*u[i]+c*u[j]
                R[i],R[j]=[c*x+s*y for x,y in zip(R[i],R[j])],[-s*x+c*y for x,y in zip(R[i],R[j])]
        if not mx:break
    d=[R[i][i] for i in range(n)]
    for k,x in enumerate(d):
        if x<0:
            for i,r in enumerate(A):
                y=V[i][k]*x
                for j in range(n): r[j]-=y*V[j][k]
    return d

def run(N,u,nit=200,show=False):
    G,v,L=gram(N,u)
    H=[list(map(float,r)) for r in G]
    A=[r[:] for r in H]
    for k in range(nit):
        C=[r[:] for r in H]
        for l in L:
            mean=sum(A[i][j] for i,j in l)/len(l)
            for i,j in l: C[i][j]=C[j][i]=H[i][j]+A[i][j]-mean
        err=0
        for o in (0,8):
            D=[[2*C[i][j]-A[i][j] for j in range(o,o+8)] for i in range(o,o+8)]
            project(D)
            for i,r in enumerate(D,o):
                for j,y in enumerate(r,o):
                    t=y-C[i][j]
                    A[i][j]+=t
                    err=max(err,abs(t))
        if err<1e-11:break
    print(N,k,err)
    if show:
        print(v)
        for o in (0,8):
            for r in C[o:o+8]:print(' '.join(f'{x:7.4f}' for x in r[o:o+8]))
            print(sorted(round(x,8) for x in project([r[o:o+8] for r in C[o:o+8]])))
    return C

if __name__=='__main__':
    for N,u in [(27,3),(300,4),(301,Q(25,9)),(857,2),(25,3),(3,Q(25,9)),(23,5),(24,4),(60,2)]:
        run(N,u,300,show=N in (301,857))
