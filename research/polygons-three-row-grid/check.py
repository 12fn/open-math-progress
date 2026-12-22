"""Standalone checker. No imports from generation or scouting code."""
from fractions import Fraction as F
from math import isqrt, gcd
from pathlib import Path
import re
import sys

def require(ok, why):
    if not ok:
        raise ValueError(why)

def exact(n):
    # Central binomial expansion, proof.md section 5.
    if n < 3:
        return n - 1
    result = 4*(n-2)
    h = F((n-1)*(n-2))
    for k in range(1,n-1):
        result += h*(2*k + F(4*(n+k-2)*(n-2-k),2*k+1))
        require(result.denominator == 1, 'nonintegral contribution')
        h *= F((n-1-k)*(n-2-k)*(n+k-2),(k+1)**3)
    return int(result)

def geometry(n):
    # Root at bottom left. Visit every order with visible edges and no crossings.
    points = [(i,j) for i in range(n) for j in range(3)]
    N = len(points)
    def side(a,b,c):
        x,y = points[a]
        u,v = points[b]
        w,z = points[c]
        return (u-x)*(z-y)-(v-y)*(w-x)
    edges = [(i,j) for i,(x,y) in enumerate(points)
                   for j,(u,v) in enumerate(points) if i < j and gcd(u-x,v-y) == 1]
    adj = [[] for _ in points]
    blocked = {}
    for t,(a,b) in enumerate(edges):
        adj[a].append((b,1<<t))
        adj[b].append((a,1<<t))
        blocked[1<<t] = sum(1<<k for k,(c,d) in enumerate(edges)
            if side(a,b,c)*side(a,b,d)<0 and side(c,d,a)*side(c,d,b)<0)
    def visit(i,used,ban):
        if used == (1<<N)-1:
            return sum(j == 0 and not ban & bit for j,bit in adj[i])
        return sum(visit(j,used | (1<<j),ban | blocked[bit])
                   for j,bit in adj[i] if not used & (1<<j) and not ban & bit)
    oriented = visit(0,1,0)
    require(oriented % 2 == 0, 'odd oriented count')
    return oriented//2

def atan_interval(d):
    partial = sum(F((-1)**j,(2*j+1)*d**(2*j+1)) for j in range(16))
    return partial, partial + F(1,33*d**33)

def bounds(path):
    raw = path.read_text()
    require(re.fullmatch(r'\d+\.\d{8} \d+\.\d{8}\n',raw), 'interval format')
    lo,hi = map(F,raw.split())
    a,b = atan_interval(5)
    c,d = atan_interval(239)
    p,q = 16*a-4*d,16*b-4*c
    scale = 10**30
    k = isqrt(5*scale**2)
    require(hi-lo == F(1,10**8) and lo>66 and p>0 and
            lo**2 < p*p*(445+199*F(k,scale))/2 and
            q*q*(445+199*F(k+1,scale))/2 < hi**2,'bad constant enclosure')
    return lo

def check(folder):
    low = bounds(folder/'bounds.txt')
    published = (folder/'oeis.txt').read_text().splitlines()
    published = [s for s in published if s and not s.startswith('#')]
    require(len(published)==22, 'OEIS length')
    rows = (folder/'terms.txt').read_text().splitlines()
    sizes = list(range(1,101))+[500,2000,5000]
    require(len(rows)==len(sizes),'row count')
    vals = []
    L,M = 2,0
    previous = 0
    for n,line in zip(sizes,rows):
        i,num,s = line.split()
        require(i==str(n) and num==str(exact(n)), f'count at {n}')
        if n<=22:
            require(published[n-1]==f'{n} {num}',f'OEIS at {n}')
        if n<=4:
            require(geometry(n)==int(num),f'geometry at {n}')
        # (L + M sqrt(5))/2 = phi^(5n)
        for _ in range(5*(n-previous)):
            L,M = (L+5*M)//2,(L+M)//2
        previous = n
        if n==1:
            require(s=='-', 'undefined ratio at 1')
            continue
        require(re.fullmatch(r'[1-9]\d*\.\d{10}',s), 'ratio format')
        scale = 10**10
        target = int(s.replace('.',''))
        left = (2*target-1)*n*int(num)-scale*L
        right = left+2*n*int(num)
        require(0<left and left**2<5*(scale*M)**2<right**2,f'rounding at {n}')
        vals.append(F(s))
    eps = F(1,10**10)
    require(vals[0]+eps<low and vals[0]>vals[1]+eps and all(v+eps<w for v,w in zip(vals[1:],vals[2:]))
            and vals[-1]+eps<low,'sample ordering')
    print('OK: exact counts and ratios, OEIS 1..22, geometry 1..4, interval and sample ordering')

if __name__=='__main__':
    sys.set_int_max_str_digits(0)
    try:
        check(Path(sys.argv[1] if len(sys.argv)>1 else '.'))
    except ValueError as error:
        sys.exit('REJECT: '+str(error))
