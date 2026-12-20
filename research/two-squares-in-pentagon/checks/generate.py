"""Untrusted exploratory calculation. Write its stdout to checks/cert.json."""
import json
from math import cos, sin, tan, pi, hypot, floor
from decimal import Decimal as D, getcontext

# Work with unnormalised wall vectors, but evaluate projections by unit angles.
p = tan(pi / 10)
r = tan(pi / 5)
def projection(z, x, y):
    from math import atan, atan2
    theta = atan(z) + atan2(y, x)
    return hypot(1, z) * hypot(x, y) * (abs(sin(theta)) + abs(cos(theta)))

def test(which, t, z):
    weights = ([(1-p*(r-t),0,-1), (r/2,-1,-p), (r/2-t,1,-p)] if which == 'A'
               else [((1+t/r)/2,r,1), ((1-t/r)/2,-r,1)])
    gap = projection(z,t,1) - (2+r-0.7*t)*hypot(1,z)
    for mult,x,y in weights:
        gap += mult * projection(z,x,y)
    return floor(gap*10**9)

# Compute a proposed M from the two top edges meeting above the base.
getcontext().prec = 50
root = (5-2*D(5).sqrt()).sqrt()
height = (1+(1+root*root).sqrt())/(2*root)
M = 1+(height-1)/(1+root/2)
cert = {'r_floor_18':floor(root*10**18),
        'M_floor_14':floor(M*10**14),
        'gaps_floor_9':{}}
for w, slope in [('A',p),('B',r)]:
    for t in (0,1/3):
        for name,z in [('left',-1),('negative',-slope),('zero',0),
                       ('third',1/3),('positive',slope),('right',1)]:
            if t or z:
                key = w+('/third/' if t else '/zero/')+name
                cert['gaps_floor_9'][key] = test(w,t,z)
print(json.dumps(cert, indent=2))
