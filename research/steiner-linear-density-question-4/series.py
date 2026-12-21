"""Exact series evaluation. Fast integer certificates for the first seven terms.
The general fallback uses rational Phase I simplex with Bland's rule.
It is intended as a reference implementation for small inputs.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement
import sys


def require(test):
    if not test:
        raise ValueError("certificate failed")


def pairs(m):
    return [(i,j) for j in range(m) for i in range(j+1)]


def edge(i,j):
    return i*(i+1)//2+j if i>j else j*(j+1)//2+i


def rows(i,j,l):
    return edge(i,j),edge(i,l),edge(j,l)


def cols(m,k):
    for i,j,l in combinations_with_replacement(range(m),3):
        if l-i >= k:
            yield rows(i,j,l)


def demand(m):
    return [1 if i==j else 2 for i,j in pairs(m)]


def certify_yes(m,k,w):
    scale = 10**17
    reserve = scale//10**6
    residual = [x*scale for x in demand(m)]
    require(0 < 2*k < m and len(w)==len(residual))
    def value(a,b,c):
        return reserve+max(w[a]+w[b]+w[c],0)
    for a,b,c in cols(m,k):
        y = value(a,b,c)
        residual[a] -= y
        residual[b] -= y
        residual[c] -= y

    # Signed correction for six times the error. See Section 2 for the
    # relations in the quotient that give these identities.
    delta = defaultdict(int)
    def add(a,b,c,x):
        delta[tuple(sorted((a,b,c)))] += x

    def diff(a,b,i,x):
        # x times (E_ai - E_a0 + E_bi - E_b0)
        add(a,b,i,x)
        add(a,b,0,-x)

    def twice(a,i,x):
        # 2x times (E_ai - E_a0)
        if a not in (0,k,m-1):
            b = 0 if a>=k else m-1
            diff(a,b,i,2*x)
            twice(b,i,-x)
        else:
            b,c = sorted({0,k,m-1}-{a})
            diff(a,b,i,x)
            diff(a,c,i,x)
            diff(b,c,i,-x)

    for (i,j),x in zip(pairs(m),residual):
        twice(i,j,3*x)
        twice(0,i,3*x)
        # Add 6x E_00.
        add(0,0,m-1,2*x)
        twice(0,m-1,-2*x)

    residual = [6*r for r in residual]
    for (i,j,l),x in delta.items():
        require(0<=i<=j<=l<m and l-i>=k)
        a,b,c = rows(i,j,l)
        require(6*value(a,b,c)+x>=0)
        residual[a] -= x
        residual[b] -= x
        residual[c] -= x
    require(not any(residual))


def certify_no(m,k,w):
    require(len(w)==len(demand(m)))
    bias = max(w[a]+w[b]+w[c] for a,b,c in cols(m,k))
    y = [bias-3*t for t in w]
    require(sum(a*b for a,b in zip(y,demand(m)))<0)
    require(all(y[a]+y[b]+y[c]>=0 for a,b,c in cols(m,k)))


def exact(m,k):
    """General test F. Start with artificial unit columns and minimize their sum."""
    if k<=0:
        return 1
    if k>=m:
        return 0
    b = demand(m)
    d = len(b)
    A = list(cols(m,k))
    t = len(A)
    # Each row contains a row of the current inverse basis and its RHS.
    basis = [t+i for i in range(d)]
    R = [[Fraction(i==j) for j in range(d)]+[Fraction(b[i])] for i in range(d)]
    while True:
        artificial = [i for i,j in enumerate(basis) if j>=t]
        if all(R[i][-1]==0 for i in artificial):
            return 1
        y = [sum(R[i][l] for i in artificial) for l in range(d)]
        def column(j):
            return A[j] if j<t else (j-t,)
        entering = next((j for j in range(t+d)
                         if sum(y[l] for l in column(j))>int(j>=t)),None)
        if entering is None:
            require(sum(y[i]*b[i] for i in range(d))>0)
            require(all(y[a]+y[b0]+y[c]<=0 for a,b0,c in A))
            return 0
        v = [sum(row[l] for l in column(entering)) for row in R]
        i = min((R[h][-1]/x,basis[h],h) for h,x in enumerate(v) if x>0)[2]
        R[i] = [x/v[i] for x in R[i]]
        for h in range(d):
            if h!=i and v[h]:
                R[h] = [a-v[h]*u for a,u in zip(R[h],R[i])]
        basis[i] = entering


def evaluate(n):
    known = {}
    with open("digits.txt") as f:
        for line in f:
            m,k = map(int,line.split())
            known[m] = (k, list(map(int,next(f).split())), list(map(int,next(f).split())))
    q = 0
    for r in range(1,n+1):
        m = 2**r
        if m in known:
            k,yes,no = known[m]
            certify_yes(m,k,yes)
            certify_no(m,k+1,no)
        else:
            k = 2*q + exact(m,2*q)+exact(m,2*q+1)-1
        require(abs(k-2*q)<=1)
        print("r",r,"m",m,"q",k,"digit",k-2*q,"partial sum",Fraction(k,m))
        q = k
    return Fraction(q,2**n)


if __name__ == "__main__":
    evaluate(int(sys.argv[1]) if len(sys.argv)>1 else 7)
