"""Explore crossing locations, then propose decimal cells. No proof logic."""
import math
from decimal import Decimal, getcontext
getcontext().prec=55
from pathlib import Path

def sign_score(l,x):
    mass = math.exp(-x)
    terms = [-x*mass if l==2 else 0]
    for k in range(1,1050):
        mass *= x/k
        if k>=l:
            terms.append(2*(k+1-2*l)*mass/(k*(k-1)))
    return math.fsum(terms)

def cell(l):
    a,b = 1.,3.*l+5
    for _ in range(60):
        mid=(a+b)/2
        if sign_score(l,mid)>0: b=mid
        else: a=mid
    # Refine in decimal to avoid endpoint ambiguity at larger means.
    x=Decimal(a)
    for _ in range(2):
        y=dy=Decimal(0)
        if l==2:
            y=-x
            dy=Decimal(-1)
        mass=Decimal(1)
        for k in range(1,1050):
            mass=mass*x/k
            if k>=l:
                term=mass*(2*(k+1-2*l))/(k*(k-1))
                y+=term
                dy+=k*term/x
        x -= y/dy
    return int(x*10**32)

if __name__=='__main__':
    Path('switches.txt').write_text(''.join(f'{l} {cell(l)}\n' for l in range(2,204)))
