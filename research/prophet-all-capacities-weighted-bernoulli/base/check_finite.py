"""Exact compressed-count verification, independent of the optimizer and Lean.
The finite certificate uses the family defined in proof.md (tie prices).
"""
from fractions import Fraction
from math import comb
import json
import sys

def check(cert):
    d,n,m,J = (cert[key] for key in ('D','n','m','jackpot'))
    if not all(type(t) is int for t in (d,n,m,J)) or not (d>1 and min(m,n)>=3 and J>1):
        raise ValueError('invalid parameters')
    lo,hi = Fraction(cert['lower']),Fraction(cert['upper'])
    if not Fraction('0.6852488491048') <= lo < hi <= Fraction('0.6852488491049'):
        raise ValueError('invalid enclosure')
    # Binomial histograms, counts at 3 include the entire upper tail.
    def histogram(k):
        ways = [comb(k,i)*pow(d-1,k-i) for i in range(3)]
        return ways+[pow(d,k)-sum(ways)]
    X,Y = histogram(n),histogram(m)
    scale = sum(X)*sum(Y)
    a = (sum(X)-X[0])*sum(Y)
    b = a-X[1]*Y[0]
    if not 0 < b < a < scale:
        raise ValueError('invalid order')
    # The paper's marginal calculation gives online in units of 1/scale.
    online = (scale+a+b)*J*scale
    # Average over the 32 capped count triples, sorting each realization.
    offline = 0
    for i,u in enumerate(X):
        for j,v in enumerate(Y):
            for hit,weight in [(0,J-1),(1,1)]:
                bids = [b]*3+[a]*j+[scale]*i+[J*scale]*hit
                offline += weight*u*v*sum(sorted(bids)[-3:])
    if not (lo*offline < online < hi*offline and 100000*online < 68525*offline):
        raise ValueError('ratio outside the asserted bracket')
    print('Verified',n+m+4,'offers, ratio in',cert['lower'],cert['upper'])

if __name__ == '__main__':
    with open(sys.argv[1] if len(sys.argv)>1 else 'finite.json') as f:
        check(json.load(f))
