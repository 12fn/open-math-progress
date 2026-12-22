"""Separate floating-point stress test. Sample transfer ellipses, intersect
them with the two endpoint ellipses and try both senses and all contacts."""
from math import sqrt, hypot
import csv

def contacts(L,X,Y,s,b):
    # t on unit circle with (L*S-s_i).t = 1-L^2
    A,B,C = L*X-s,L*Y-b,1-L*L
    R = A*A+B*B
    if R==0:  # coincident endpoint in this grid, or no intersection
        if C!=0: return []
        return [0.] if L==1 else [2*(1-hypot(s,b))]
    if C*C>R:
        return []
    d = sqrt(R-C*C)
    costs = []
    for j in (-1,1):
        u,v = (A*C-j*B*d)/R,(B*C+j*A*d)/R
        assert abs(L*L+L*(X*u+Y*v)-(1+s*u+b*v))<1e-12
        costs.append(hypot(X+L*u-(s+u),Y+L*v-(b+v)))
    return costs

def search(row):
    a,b = float(row['a']),float(row['b'])
    best,n = 1e30,0
    # L near unity on a scale set only by the endpoint separation.
    # Include asymmetric S, both signs of L and zero shifts.
    for i in range(-16,17):
        L = 1+i*a/4
        if L<=0: continue
        for j in range(-6,7):
            for k in range(-24,25):
                X,Y = j*a/4,b+k*a/4
                if hypot(X,Y)>=L: continue
                for ell in (L,-L):
                    r = contacts(ell,X,Y,a,b)
                    t = contacts(ell,X,Y,-a,b)
                    for u in r:
                        for v in t:
                            n += 1
                            best = min(best,u+v)
    print(row['e'],row['deg'],n,'grid / optimizer %.7g'%(best/float(row['found'])))
    assert n and best>=.999999*float(row['found'])

with open('map.csv') as f:
    for row in csv.DictReader(f):
        if (row['e'],row['deg']) in {('0.01','1'),('0.5','30'),('0.724','1'),
                                      ('0.9','45'),('0.9','180'),('0.95','5')}:
            search(row)
with open('path.csv') as f:
    for row in list(csv.DictReader(f))[:3]:
        search(row)
