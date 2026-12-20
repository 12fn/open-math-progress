"""Deterministic sample selection. All inputs are certificate data, no checker imports."""
from pathlib import Path
from collections import defaultdict
from math import gcd
from random import Random
from fractions import Fraction as F
root=Path(__file__).resolve().parent.parent
def table(name):
    return [tuple(map(int,line.split())) for line in (root/name).read_text().splitlines()]
def triple(row,e):
    B,q,a,p,d=row
    n=q<<e
    b=a*(p*n//d)-(a*p//d)*n
    return B.bit_length()-1+e,n,a,b
def odd_cases():
    rng=Random(357103)
    for e in (0,1,10,11,12,13,14,15,16,17,22,28):
        yield 'gap',triple((2**37,688650664411,163,28195,114688),e)
    rows=defaultdict(list)
    for name in ['b%d.txt'%i for i in range(38,42)]+['upper.txt']:
        for row in table(name): rows[row[0].bit_length()-1].append(row)
    for K,data in sorted(rows.items()):
        # Uniform random sample without replacement, plus maximal a.
        sample=rng.sample(data,min(len(data),36))+[max(data,key=lambda x:x[2])]
        for i,row in enumerate(sample):
            M=([49,50,51,52,53,54,K,K+1,K+12,K+13,K+18][i%11]
               if K<42 else [K,K+13,K+12,max(K,54)][i%4])
            yield 'K%d'%K,triple(row,M-K)

def power_groups():
    rng=Random(151570)
    for e,name in [(11,'eleven.txt'),(12,'twelve.txt')]:
        a=2**(e-2)
        choices={(q,m):list(zip(r[::2],r[1::2])) for q,m,*r in table(name)}
        for M in range(e+40,e+44):
            B=2**(M-e)
            for i in range(15):
                q=rng.randrange(5*B+1,28*B//5,2)
                while q%5==0:q+=2
                assert 5*B<q and 5*q<28*B and gcd(q,5*a)==1
                yield 'power%d'%e,[(M,q<<e,a,(4*C*q+h)//5)
                         for C,h in choices[q%(5*a),M%4]]
