"""Verify the ALOHA witness. Standard library only.."""
import json
import sys
from fractions import Fraction as F
from itertools import product
from pathlib import Path

def require(test, why):
    if not test:
        raise ValueError(why)

def unique(pairs):
    data = dict(pairs)
    require(len(data) == len(pairs), 'duplicate key')
    return data

def backward(shared):
    # Strict CDF on a shrinking triangle of times and rectangular thresholds.
    # For cutoff i>0 an arrival a and service s give preimage cutoff
    # i-a+s if i>a and zero otherwise. The start at zero has CDF 1
    # at all pairs of positive cutoffs.
    pairs = [(0,0),(1,1)] if shared else list(product(range(2), repeat=2))
    table = [[int(i*j > 0) for j in range(26)] for i in range(26)]
    scale = 1
    for n in range(24,0,-1):
        def entry(i,j):
            if min(i,j) == 0:
                return 0
            value = 0
            for s,t in pairs:
                # Condition on which arrivals fit under the two cutoffs.
                value += 9*table[i+s][j+t]
                if i > 1:
                    value += 3*table[i-1+s][j+t]
                if j > 1:
                    value += 3*table[i+s][j-1+t]
                if min(i,j) > 1:
                    value += table[i-1+s][j-1+t]
            return value
        table = [[entry(i,j) for j in range(n+1)] for i in range(n+1)]
        scale *= 16*len(pairs)
    return F(4*table[1][1],5*scale)

def verify(c):
    require(set(c) == {'attempt','arrival','laws','stationary','slot24'}, 'fields')
    require(c['attempt'] == ['1']*3, 'access')
    require(c['arrival'] == ['1/4','1/4','33/160'], 'rates')
    a,_,b = map(F,c['arrival'])
    names = ['independent','shared']
    for key in ('laws','slot24'):
        require(set(c[key])==set(names), key)
    # A mask has bit i-1 for user i. Each atom combines a potential
    # service mask with a weight. Verify complete laws against the model.
    marg = {}
    for name in names:
        atoms = c['laws'][name]
        require(set(atoms) == set(map(str,range(8))), 'support')
        w = [F(atoms[str(u)]) for u in range(8)]
        require(min(w)>=0 and sum(w)==1,'not a law')
        for u in range(8):
            pair = F(1,4) if name=='independent' else F(int(u%4 in (0,3)),2)
            require(w[u]==pair*(F(4,5) if u&4 else F(1,5)), 'coin law')
        require(w[0]>0 and w[7]>0, 'path atoms')
        def wins(s,u):
            return s & u & (3 if s & 3 else 7)
        marg[name] = []
        for s in range(8):
            for i in (1,2,4):
                q = sum((w[u] for u in range(8) if wins(s,u)&i),F(0))
                expected = F(0) if not s&i else (F(1,2) if i<4 else F(4,5)*int(s==4))
                require(q==expected,'singleton')
                marg[name].append(q)
            for t,u in product(range(8),repeat=2):
                if s&t == s:
                    require(wins(t,u)&s == wins(t,u)&s&wins(s,u),'dominance')
    require(marg[names[0]]==marg[names[1]],'unequal')
    # Check a geometric tail certificate via local fluxes, including
    # normalization. No root finding or simulated stationary estimate.
    st = c['stationary']
    require(set(st)=={'empty','one','ratio','given0','given1','ind','lower','gap'},'stationary keys')
    z,h,r,g0,g1,x,y,d = (F(st[k]) for k in
        ['empty','one','ratio','given0','given1','ind','lower','gap'])
    require(z>0 and h>0 and 0<r<1 and z+h/(1-r)==1,'normalization')
    p=marg['shared'][3]  # transmitting set {1}, first user
    require(a*z==h*p*(1-a) and a*(1-p)==r*p*(1-a),'flux')
    require((g0,g1)==((1-a)*z,(1-a)*(z+h)),'last coin')
    alone=marg['shared'][4*3+2]
    require(x==alone*z*z and y==alone*((1-p)*g0*g0+p*g1*g1),'opportunities')
    require(b-x==y-b==d>0,'separation')
    for name in names:
        require(str(backward(name=='shared'))==c['slot24'][name], 'transient '+name)
    return f'{x} < {b} < {y}, margins {d}. Both 24-step values verified.'

if __name__=='__main__':
    path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('certificate.json')
    print(verify(json.loads(path.read_text(),object_pairs_hook=unique)))
