"""Alternative exact checks using offsets 1/4, 1/2, 3/4 and a norm bound."""
from fractions import Fraction
from itertools import accumulate


def test(p):
    if not p:
        raise ArithmeticError("test failed")


def audit(name, lower):
    cells = [list(map(int,line.split())) for line in open(name)]
    m,k,a,b,S,F = cells.pop(0)
    test(k>=1 and m>=2*k+3 and min(a,b)>0)
    test(len(cells)==m*(3 if lower else 1) and all(len(r)==m for r in cells))
    widths = ([a]*(m%k) + [b]*(k-m%k))*(m//k) + [a]*(m%k)
    Z = list(accumulate(widths,initial=0))
    span = 4*Z[k]
    for i in range(m-k+1):
        test(4*(Z[i+k]-Z[i])==span)
    # Test the geometric span on one representative of the offset simplex.
    x,y,z = [[4*Z[i]+f*widths[i] for i in range(m)] for f in [1,2,3]]
    if lower:
        test(S>0 and F>0)
        U,V,W = cells[:m],cells[m:2*m],cells[2*m:]
        A,B,C = [[[S*p*q for q in widths] for p in widths] for _ in range(3)]
    else:
        total = sum(sum(u*v*w for v,w in zip(widths,row)) for u,row in zip(widths,cells))
        test(total<0)
    count = 0
    for l,r in enumerate(z):
        for j,q in enumerate(y):
            for i,p in enumerate(x):
                if max(p,q,r)-min(p,q,r)<span:
                    continue
                count+=1
                if lower:
                    t = b*b*(F+max(U[i][j]+W[j][l]+V[i][l],0))
                    A[i][j] -= t
                    B[i][l] -= t
                    C[j][l] -= t
                else:
                    test(cells[i][j]+cells[j][l]+cells[i][l]>=0)
    print(name, Fraction(Z[k],Z[-1]), count, "words")
    if lower:
        error = sum(sum(map(abs,row)) for R in [A,B,C] for row in R)
        # By the correction formula in the paper, seven terms times
        # at most eleven signed words per replacement.
        test(77*error < F*b*b)
        print("strict reserve after worst-case correction", F*b*b-77*error)
    else:
        print("total",total)
    return Fraction(Z[k],Z[-1])


if __name__=="__main__":
    test(audit("upper.txt",False)>audit("lower.txt",True)>Fraction(5,18))
