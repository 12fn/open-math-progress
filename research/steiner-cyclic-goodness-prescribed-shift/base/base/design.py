"""Explicit cyclic Steiner systems. Print starters with orbit lengths, or every block."""
from endpoints import positions
from table import middle

def starters(v):
    if v<37 or v%6 not in (1,3):
        raise ValueError("expected v >= 37 congruent to 1 or 3 modulo 6")
    t,r=divmod(v,18)
    s,k,pairs=middle(t,r)
    N=v//2-2*s
    orbits=[(v,(0,x,x+y)) for x,y in pairs]
    orbits.extend((v,(0,b-a,N+b)) for a,b in positions(s))
    if v%3==0:
        orbits.append((v//3,(0,v//3,2*(v//3))))
    return k,orbits

def blocks(v):
    for size,row in starters(v)[1]:
        for i in range(size):
            yield tuple((x+i)%v for x in row)

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('v',type=int)
    parser.add_argument('--all',action='store_true',help='stream all blocks, three labels per line')
    args=parser.parse_args()
    if args.all:
        for b in blocks(args.v):print(*b)
    else:
        k,orbits=starters(args.v)
        print('# v =',args.v,' k =',k)
        print('# orbit-size  x  y  z')
        for length,b in orbits:print(length,*b)
