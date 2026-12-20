"""An integer-only verifier, with central differences exact for quadratics.
No packages or search code required. See proof.md for the contraction argument."""
from pathlib import Path
from itertools import combinations
import sys

S = 10**24
D = 10**33
N = 71
M = 10**10

def require(cond,why):
    if not cond:
        raise ValueError(why)

def evaluate(t):
    # S^2 times the system evaluated at t/S. Pairs are real/imaginary.
    root = t[0]
    def z(j,k):
        a = 1+20*j+2*k
        return t[a],t[a+1]
    def rhs(w,i,j):
        # 6 times the desired inner product, scaled by S
        if i==0:
            if w!=0:
                return 6*S if i==j else 0
            return (9*S-3*root if j==0 else 3*root-3*S)
        return 6*S*(i==j)+(S-root,4*S-2*root,-2*S)[w]
    yield root**2-3*S*S
    for w,edges in enumerate(((0,8,9),(1,2,4,5),(3,6,7))):
        for i in range(len(edges)):
            for j in range(i,len(edges)):
                re = im = 0
                for k in edges:
                    a,b = z(i,k)
                    c,d = z(j,k)
                    re += a*c+b*d
                    im += a*d-b*c
                yield 6*re-rhs(w,i,j)*S
                if i!=j:
                    yield im
        if w!=1:
            for k in edges:
                for part in range(2):
                    yield S*sum(z(j,k)[part] for j in (1,2,3))-(root if w==0 else 0)*z(0,k)[part]
    # ordered edges 12,13,14,15,23,24,25,34,35,45
    for j in range(4):
        for l,(k,h) in enumerate(combinations(range(1,4),2),7):
            re = im = 0
            for e,f,sign in ((0,l,1),(k,h+3,-1),(h,k+3,1)):
                a,b = z(j,e)
                c,d = z(j,f)
                re += sign*(a*c-b*d)
                im += sign*(a*d+b*c)
            yield re
            yield im

def check(path):
    rows = [list(map(int,s.split())) for s in Path(path).read_text().splitlines()]
    require(len(rows)==81 and all(len(r)==N+1 for r in rows),'shape')
    X,*R = zip(*rows)
    require(max(abs(v) for col in R for v in col)<=M,'direction size')
    require(min(X[0],*(abs(X[j]) for j in (1,21,41,61))) > N*M,'sign/pivot')
    F = list(evaluate(X))
    require(len(F)==N,'equation count')
    c = max(map(abs,F))
    require(4*c<=D,'residual')
    e = 0
    for j,dr in enumerate(R):
        plus = evaluate([x+y for x,y in zip(X,dr)])
        minus = evaluate([x-y for x,y in zip(X,dr)])
        for i,(a,b) in enumerate(zip(plus,minus)):
            e = max(e,abs(a-b-2*D*(i==j)))
    require(4*N*e<=2*D,'linear part')
    # At most 64 total absolute coefficient per polynomial (see proof).
    require(8*64*(N*M)**2<=D,'quadratic tail')
    print('twelve OK: max constant =',c,', max doubled linear error =',e)

if __name__=='__main__':
    check(sys.argv[1] if len(sys.argv)>1 else 'twelve.txt')
