"""Explicit STS. The columns in starter mode are step, count, three points."""
import sys
sys.path.insert(0,'base')
from endpoints import positions
from table import middle as old_middle
from formulas import near, middle, row, decode

def starters(v):
    if v<37 or v%6 not in (1,3):
        raise ValueError('expected v >= 37 congruent to 1 or 3 modulo 6')
    t,r=divmod(v,18); n,h=divmod(t,2)
    if r in (3,7) or (r==13 and h):
        s,k,pairs=old_middle(t,r)
        if r==3:yield 1,v//3,(0,v//3,2*(v//3))
    else:
        s=t-(r in (1,13))
        X,Y,M,J,pairs=middle(r,t,n,h,t%6,v in (45,49,81))
        skip=set(J)
        pairs=pairs+[row(t,X,Y,M,j) for j in range(2*t+1) if j not in skip]
        if r in (9,15):
            D=set(range(s+1,v//2-2*s+1))
            for x,y in pairs:
                for i in (x,y,x+y):D.remove(i)
            for x,y,z,c in decode(r,-t if v in (45,81) else t%6,sorted(D)):
                assert z==min(x+y,v-x-y)
                yield 3,v//3,(c,c+x,c+x+y)
    for x,y in pairs:yield 1,v,(0,x,x+y)
    for a,b in (near if r==1 else positions)(s):
        yield 1,v,(0,b-a,v//2-2*s+b)

def blocks(v):
    for step,count,T in starters(v):
        for i in range(count):yield tuple((x+step*i)%v for x in T)

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('v',type=int)
    p.add_argument('--all',action='store_true')
    args=p.parse_args()
    if args.all:
        for T in blocks(args.v):print(*T)
    else:
        for step,count,T in starters(args.v):print(step,count,*T)
