"""Independent exact checker of the symbolic elimination certificate. No imports from discovery."""
import json
from itertools import product
from pathlib import Path
from sys import argv

def determinant(M):
    # Integer row elimination with exact divisions.
    a = [row[:] for row in M]
    prev = sign = 1
    for j in range(len(a)-1):
        if a[j][j]==0:
            i = next((i for i in range(j+1,len(a)) if a[i][j]),None)
            if i is None:
                return 0
            a[i],a[j] = a[j],a[i]
            sign = -sign
        for i in range(j+1,len(a)):
            for k in range(j+1,len(a)):
                u,rem = divmod(a[j][j]*a[i][k]-a[i][j]*a[j][k],prev)
                if rem:
                    raise ArithmeticError('division')
                a[i][k] = u
        prev = a[j][j]
    return sign*a[-1][-1]

def interpolate(vals):
    # freestanding degree <=6 interpolation in the second variable at 0,...,6
    from math import factorial
    a = [0]*7
    basis = [1]
    for i in range(7):
        c,rem = divmod(vals[0],factorial(i))
        if rem:
            raise ArithmeticError('interpolation')
        for j,b in enumerate(basis):
            a[j]+=b*c
        basis = [v-i*u for v,u in zip([0]+basis,basis+[0])]
        vals = [u-v for u,v in zip(vals[1:],vals)]
    return a

def elimination(x):
    # Generate the orbit sums directly from the two endpoints of each gap.
    cells = list(product(range(3),repeat=2))
    def orbit(i):
        return i.count(1)
    def dist(i,j):
        return sum(abs(a-b) for a,b in zip(i,j))
    A = []
    sizes = [sum(orbit(i)==k for i in cells) for k in range(3)]
    for h in range(3):
        i = next(i for i in cells if orbit(i)==h)
        A.append([sum(x**(4-dist(i,j)) for j in cells if orbit(j)==k) for k in range(3)])
    numer,denom = [],[]
    for z in range(7):
        M = [[(1-x)*(i==j)-z*(1-z)*A[i][j] for j in range(3)] for i in range(3)]
        v = [1-z*x**k for k in range(3)]
        denom.append(determinant(M))
        border = [row+[b] for row,b in zip(M,v)]+[[-s*b for s,b in zip(sizes,v)]+[0]]
        numer.append(determinant(border))
    rows = []
    for values in [numer,denom]:
        p = interpolate(values)
        rows.extend([[0]*j+p+[0]*(5-j) for j in range(6)])
    return determinant(rows)

def check(path):
    desc = json.loads(Path(path).read_text())
    factors = desc['factors']
    if type(desc['constant'])!=int or not all(type(k)==int and k>0 and
            all(type(b)==int for b in t) for t,k in factors):
        raise ValueError('format')
    if sum((len(t)-1)*k for t,k in factors)>144:
        raise ValueError('degree bound')
    for x in range(2,147):
        y = desc['constant']
        for t,k in factors:
            y *= sum(b*x**i for i,b in enumerate(t))**k
        if elimination(x)!=y:
            raise ValueError(f'resultant mismatch x={x}')
    print('verified determinant identity at 145 integers')
if __name__=='__main__':
    check(argv[1] if len(argv)>1 else 'cert/resultant.json')
