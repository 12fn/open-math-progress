# Pure-python complex ALS (with small Tikhonov damping) trying to fit T by R product terms.
import itertools, random, cmath, sys
R=int(sys.argv[1]); starts=int(sys.argv[2]); iters=int(sys.argv[3]); seed=int(sys.argv[4])
B=[0,1]; idx=list(itertools.product(B,repeat=5))
T={x:(-1)**(x[0]*x[1]+x[1]*x[2]+x[2]*x[3]+x[3]*x[4]+x[4]*x[0]) for x in idx}
def solve(A,b):
    n=len(A); M=[row[:]+[b[i]] for i,row in enumerate(A)]
    for c in range(n):
        p=max(range(c,n),key=lambda r:abs(M[r][c])); M[c],M[p]=M[p],M[c]
        piv=M[c][c]
        for r in range(n):
            if r!=c and M[r][c]!=0:
                f=M[r][c]/piv
                for k in range(c,n+1): M[r][k]-=f*M[c][k]
    return [M[i][n]/M[i][i] for i in range(n)]
def resid(F):
    s=0
    for x in idx:
        v=sum(F[0][r][x[0]]*F[1][r][x[1]]*F[2][r][x[2]]*F[3][r][x[3]]*F[4][r][x[4]] for r in range(R))
        s+=abs(v-T[x])**2
    return s**0.5
rng=random.Random(seed); best=(1e9,None)
for st in range(starts):
    F=[[[complex(rng.gauss(0,1),rng.gauss(0,1)) for _ in B] for r in range(R)] for m in range(5)]
    lam=1e-3
    for it in range(iters):
        for m in range(5):
            # unknowns F[m][r][y], y in B: design columns (r,y)
            rows=[];rhs=[]
            for x in idx:
                coef=[0j]*(2*R)
                for r in range(R):
                    p=1
                    for k in range(5):
                        if k!=m: p*=F[k][r][x[k]]
                    coef[2*r+x[m]]=p
                rows.append(coef); rhs.append(T[x])
            n=2*R
            A=[[sum(rows[t][i].conjugate()*rows[t][j] for t in range(32))+(lam if i==j else 0) for j in range(n)] for i in range(n)]
            bb=[sum(rows[t][i].conjugate()*rhs[t] for t in range(32))+lam*F[m][i//2][i%2] for i in range(n)]
            sol=solve(A,bb)
            F[m]=[[sol[2*r],sol[2*r+1]] for r in range(R)]
        if it%50==49: lam=max(lam*0.7,1e-12)
    res=resid(F); nrm=max(abs(F[m][r][y]) for m in range(5) for r in range(R) for y in B)
    print(f"start {st} residual {res:.3e} maxentry {nrm:.3e}",flush=True)
    if res<best[0]: best=(res,nrm)
print("BEST",best)
