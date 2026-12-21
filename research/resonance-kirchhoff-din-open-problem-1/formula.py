"""Scalar starphene formula from proof.md. Run to generate the small regression set."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
import json

def arm(h, M, n):
    # Indices go from root to tip. A = weighted path Laplacian + 2 diag(r).
    P = (M-1)//(h+1)
    R = F(P,M)
    def rail(j):
        if j<0 or j>=2*h: return 0
        x=(h-j//2)*R
        return 1-x if j%2 else x
    long = 0
    # determinant at 0 and first derivative, using suffix continuants
    F1,d1,F2,d2 = 1,0,0,0
    for j in range(2*h,-1,-1):
        p = rail(j)
        if j<2*h:
            long += (2*h-j)*(n-2*(2*h-j))/p
        a = p+rail(j-1)+(2*R if j%2==0 else 0)
        F1,d1,F2,d2 = a*F1-p*p*F2, F1+a*d1-p*p*d2, F1,d1
    r = 2*F2/F1
    rp = (2*d2-r*d1)/F1
    return (4*h+2, long, d1/F1, r, rp)

def star(a,b,c):
    if min(a,b,c)<0: raise ValueError("negative arm")
    M = (a+1)*(b+1)*(c+1)+1
    n = 4*(a+b+c)+6
    arms = [arm(h,M,n) for h in (a,b,c)]
    T = 3*M + sum(A[3] for A in arms)
    K = sum(L+n*(tr+rp/T) for _,L,tr,r,rp in arms)
    for (x,_,_,r,_),(y,_,_,s,_) in combinations(arms,2):
        D = M+(r+s)/2
        K += x*y*(D-D*D/T-(r+s)/4)
    return M,K

def cases():
    for s in range(13):
        for a,b,c in combinations_with_replacement(range(s+1),3):
            if a+b+c==s and (a>0 or (a,b,c) in [(0,0,0),(0,0,1),(0,0,2),(0,1,1)]):
                yield a,b,c

if __name__ == '__main__':
    rows=[]
    for triple in cases():
        m,k = star(*triple)
        rows.append([*triple,m,k.numerator,k.denominator])
    print('[\n'+',\n'.join('  '+json.dumps(row) for row in rows)+'\n]')
