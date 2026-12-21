"""Coordinate maximization for discovery only."""
from groups import E, bit
from math import atan2, cos, dist, hypot, pi, sin
from random import Random

def tensor(N):
    return {x:(-1)**(x.bit_count()//2+bit(N,x%16)) for x in E}

def peak(N,count=50):
    rng=Random(0)
    vals=[]
    t=tensor(N)
    for _ in range(count):
        u=[[cos(y),sin(y)] for y in [rng.random()*pi for i in range(5)]]
        for j in range(300):
            delta=0
            for i in range(5):
                v=[0,0]
                for x,a in t.items():
                    for k in range(5):
                        if k!=i: a*=u[k][bit(x,k)]
                    v[bit(x,i)]+=a
                r=hypot(*v)
                w=[x/r for x in v]
                delta=max(delta,dist(u[i],w))
                u[i]=w
            if delta<1e-12: break
        vals.append((r,tuple(round(atan2(b,a)/pi%1,7)%1 for a,b in u)))
    print(N,[format(x,'05b')[::-1] for x,a in t.items() if a<0])
    for a,b in sorted(set(vals),reverse=True)[:5]: print('%.12f'%a,b)

if __name__=='__main__':
    for n in (27,300,301,857,78,1155,25,281,1102):
        peak(n)
