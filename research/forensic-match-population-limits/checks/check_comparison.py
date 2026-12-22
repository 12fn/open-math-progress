"""Sign certificate for the additional comparison in proof section 8.
Interpolate each exponential coefficient from its values at consecutive D.
Uses only the standard library. Verify certificate.json with check.py first.
"""
from fractions import Fraction as F
from math import prod, factorial
from itertools import accumulate
from collections import defaultdict
from pathlib import Path
import json
import sys

here = Path(__file__).resolve().parent


def falling(d,k):
    return prod(d-j for j in range(k))


def sample(d, rows):
    # Value and derivative of the weight of each base at d.
    def table(key, scale):
        result = defaultdict(lambda: [0,0])
        for k,c,v in rows[key]:
            w = F(c*v,scale)
            result[c][0] += w*falling(d,k)
            result[c][1] += w*sum(prod(d-j for j in range(k) if j != i) for i in range(k))
        return result
    h, g = table('hU',4), table('gU',16)
    length, population = defaultdict(int), defaultdict(int)
    for a,(x,dx) in h.items():
        for b,(y,dy) in h.items():
            for e,z,dz in [(1,2*d-4,2),(F(3,2),3,0)]:
                p = x*y*z
                dp = dx*y*z + x*dy*z + x*y*dz
                for c,(u,du) in g.items():
                    q, dq = d*u, u+d*du
                    base = a*b*e*c
                    length[base] += (a*b*e-c)*p*q
                    population[base] += p*dq-dp*q
    return length, population


def interpolate(values):
    # Newton forward differences at 0,1,... in the variable d-4.
    poly = [0]*len(values)
    basis = [1]
    for i in range(len(values)):
        for j,coef in enumerate(basis):
            poly[j] += F(values[0]*coef, factorial(i))
        values = [b-a for a,b in zip(values,values[1:])]
        basis = [a-i*b for a,b in zip([0]+basis,basis+[0])]
    return poly


def run(path):
    rows = json.loads((here/'certificate.json').read_text())
    samples = [sample(d,rows) for d in range(4,19)]
    expected = {}
    for which,(name,t,degree) in enumerate([('length',0,13),('population',2,12)]):
        exps = [dict() for _ in samples]
        for base in set().union(*(s[which] for s in samples)):
            poly = interpolate([s[which].get(base,0) for s in samples])
            for i,v in enumerate(poly):
                if v:
                    exps[i][base] = v
        if any(exps[degree+1:]):
            raise ValueError('degree')
        summary = []
        for terms in exps[:degree+1]:
            partial = list(accumulate(terms[x]*x**t for x in sorted(terms,reverse=True)))
            at_one = sum(x*v for x,v in terms.items())
            if min(partial)<=0 or at_one<=0:
                raise ValueError('sign')
            summary.append([len(terms),str(min(partial)),str(partial[-1]),str(at_one)])
        expected[name] = summary
    if expected != json.loads(path.read_text()):
        raise ValueError('comparison certificate')
    print('PASS comparison')


if __name__=='__main__':
    run(Path(sys.argv[1]) if len(sys.argv)>1 else here/'comparison.json')
