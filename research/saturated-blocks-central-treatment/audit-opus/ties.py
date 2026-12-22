# Uniqueness fails even for strictly decreasing PD rho: k=3, b=2, rho=(1,7/10,3/10). Exact rational check.
from fractions import Fraction as F
import itertools
r=[F(1),F(7,10),F(3,10)]; R=[[r[abs(i-j)] for j in range(3)] for i in range(3)]
det=lambda M: M[0][0] if len(M)==1 else sum((-1)**j*M[0][j]*det([w[:j]+w[j+1:] for w in M[1:]]) for j in range(len(M)))
print("minors of R",[str(det([w[:n] for w in R[:n]])) for n in (1,2,3)])
def psdform(b,anch,lam):
    # lam*|m|^2 - var as a matrix on free coordinates of a star with anchors anch; return pivots of LDL^T
    idx=[(p,i) for p in range(b) for i in range(3) if i!=anch[p]]; n=len(idx)
    M=[[None]*n for _ in idx]
    for a,(p,i) in enumerate(idx):
        for c,(q,j) in enumerate(idx):
            s=anch[p]; var=(R[i][j]-R[i][s]-R[s][j]+R[s][s]) if p==q else F(0)
            M[a][c]=lam*((a==c)+1)-var      # |m|^2 = sum free^2 + (sum free)^2
    return M
def charsign(M):
    n=len(M); out=[]
    for m in range(1,n+1):   # all principal minors => PSD test
        for S in itertools.combinations(range(n),m): out.append(det([[M[a][c] for c in S] for a in S]))
    return min(out),det(M)
for anch in [(1,1),(1,0),(1,2),(0,0),(0,2)]:
    lo,d=charsign(psdform(2,anch,F(7,10)))
    print("anchors",anch,"E<=7/10:",lo>=0,"  7/10 is an eigenvalue:",d==0)
for anch in [(1,1,1),(1,0,1),(1,0,0),(0,0,0)]:
    lo,d=charsign(psdform(3,anch,F(7,10)))
    print("b=3 anchors",anch,"E<=7/10:",lo>=0,"  7/10 is an eigenvalue:",d==0)
