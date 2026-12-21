"""Generate a maximizing Steiner triple system with a prescribed shift.

Starter columns give step, count, then three points. Reduce points modulo v.
"""
import sys
import cyclic
import nine
import fifteen
from base.design import starters as base_starters
sys.path.insert(0,".")

def maximum(v,s):
    if v<37 or v%6 not in (1,3) or s<=0 or v%s:
        raise ValueError('expected v >= 37 congruent to 1 or 3 modulo 6, and a positive divisor s of v')
    r=v%18
    return (5*v+19)//18 - int((r in (9,15) and s==1) or (r==15 and s==5))

def starters(v,s):
    maximum(v,s)
    t,r=divmod(v,18)
    if r not in (9,15) or s%3==0:
        yield from base_starters(v)
    elif s==1:
        for x,y in cyclic.rows(v):yield 1,v,(0,x,x+y)
        yield 1,v//3,(0,v//3,2*(v//3))
    else:
        L,W=(nine if r==9 else fifteen).parts(t,s)
        for step,count,B in nine.raw(v,s,L,W):
            yield step,count,tuple(x%v for x in B)

def blocks(v,s):
    for step,count,T in starters(v,s):
        for i in range(count):
            yield tuple((x+step*i)%v for x in T)

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('v',type=int)
    p.add_argument('s',type=int)
    group=p.add_mutually_exclusive_group()
    group.add_argument('--all',action='store_true',help='print every block')
    group.add_argument('--length',action='store_true',help='print only the maximum')
    args=p.parse_args()
    try:
        if args.length:print(maximum(args.v,args.s))
        elif args.all:
            for T in blocks(args.v,args.s):print(*T)
        else:
            for step,count,T in starters(args.v,args.s):print(step,count,*T)
    except ValueError as error:
        p.error(str(error))
