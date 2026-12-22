"""Construct the certificate by expanding a tree of beliefs, merging identical subtrees."""
from fractions import Fraction as F
from functools import cache
import json

p = F(1,2), F(1,4), F(1,3), F(1,100), F(99,100)
channels = range(5)
base = [(1,2), (3,), (4,), (3,), (4,)]
rows = tuple(tuple(F(1,500) + F(99,100)*F(targets.count(i),len(targets))
                   for i in channels) for targets in base)

@cache
def drift(b):
    return tuple(sum(x*y for x,y in zip(b,col)) for col in zip(*rows))

@cache
def expand(n, battery, age, belief, on):
    def branch(spend, posterior, delivered=False):
        if n == 1:
            return F(0)
        def future(h):
            return expand(n-1, min(3, battery-spend+on),
                          1 if delivered else age+1, posterior, h)[0]
        return (99*future(on)+future(not on))/200

    wait = age+branch(0, drift(belief))
    if battery < 2:
        return (wait,)
    pairs = []
    for q,b in zip(p,rows):
        skip = age+branch(1,b)
        send = (1-q)*(age+branch(2,b)) + q*branch(2,b,True)
        pairs.append((skip, send))
    probe = sum(w*min(pair) for w,pair in zip(belief,pairs))
    return min(wait,probe), wait, probe, pairs

if __name__ == "__main__":
    _, wait, probe, pairs = expand(10,3,2,rows[0],False)
    print(json.dumps(dict(wait=wait,probe=probe,skip_send=pairs),default=str,indent=2))
