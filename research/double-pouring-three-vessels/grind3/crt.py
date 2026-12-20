from math import gcd
from collections import defaultdict
from functools import lru_cache
import sys
@lru_cache(None)
def orbit(M,h):
    delta=13 if M<1000 else 1
    shift=pow(2,-2520,h)
    y=delta*pow(2,10-M,h)%h
    r={}
    while (5+y)%h not in r:
        r[(5+y)%h]=len(r)
        y=y*shift%h
    return r

def possible(rows, x=0, m=1):
    live=[]
    for row in rows:
        options=set()
        for period,residue in row:
            g=gcd(period,m)
            if (residue-x)%g:continue
            d=period//g
            if d==1:break
            y=x+m*((residue-x)//g*pow(m//g,-1,d)%d)
            options.add((y,m*d))
        else:
            if not options:return None
            live.append(options)
    if not live:return x
    choose=min(live,key=len)
    live.remove(choose)
    for y,n in sorted(choose):
        z=possible([[(p,r) for r,p in row] for row in live],y,n)
        if z is not None:return z
    return None
def load(output):
    groups=defaultdict(list)
    for line in output.splitlines():
        M,*v=map(int,line.split())
        if len(v)%2:raise ValueError("bad pair")
        opts=set()
        for h,b in zip(v[::2],v[1::2]):
            t=orbit(M,h)
            if b in t:opts.add((len(t),t[b]))
        groups[M].append(opts)
    return groups
if __name__=='__main__':
 for m,g in load(sys.stdin.read()).items():print(m,len(g),possible(g),[len(x) for x in g])
