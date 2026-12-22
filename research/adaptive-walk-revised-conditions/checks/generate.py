"""Generate certificates using ordered edges and tuple vertices. Python 3.10+."""
from fractions import Fraction
from itertools import product
from functools import reduce
from operator import xor
import json

def generate(n):
    m = 2 ** ((n+1).bit_length()-1)
    columns = [1 + i%(m-1) for i in range(n)]
    size = 2**n
    d = 100*size
    scores = {}
    for rank,x in enumerate(product(range(2),repeat=n)):
        syndrome = reduce(xor, (c for c,b in zip(columns,reversed(x)) if b), 0)
        scores[x] = d*(2*(syndrome==0) + x[-1]) + rank
    counts = [[0]*4 for _ in range(4)]
    high = []
    walks = [0,0]
    post = 0
    for x,s in scores.items():
        best = s
        for i in range(n):
            t = scores[x[:i]+(1-x[i],)+x[i+1:]]
            counts[s//d][t//d] += 1
            post += s*t
            best = max(t,best)
        if best == s:
            high.append(s%d)
        walks[best != s] += 1
    mu = Fraction(sum(s//d for s in scores.values()),size)
    cross = sum(i*j*counts[i][j] for i,j in product(range(4),repeat=2))
    return dict(n=n,m=m,columns=columns,peaks=high,directed=counts,
                walks=walks, density=str(Fraction(len(high),size)),
                length=str(Fraction(walks[1],size)),
                covariance=str(Fraction(cross,n*size)-mu**2),
                ranked_covariance=str(Fraction(post,n*size*d*d)
                                      -Fraction(sum(scores.values()),d*size)**2))

if __name__ == '__main__':
    print(json.dumps([generate(n) for n in [5,7,8,10,12,15,16]], separators=(',',':')))
