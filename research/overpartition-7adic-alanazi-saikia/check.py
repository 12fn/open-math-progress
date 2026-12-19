#!/usr/bin/env python3
"""Standalone exact verification. Python 3 standard library, no search imports."""
import json
import sys
from fractions import Fraction
from itertools import permutations
from math import gcd, prod
from pathlib import Path

def require(ok, message):
    if not ok:
        raise ValueError(message)

def vector(row, n):
    require(type(row) is list and len(row) == n and all(type(x) is int for x in row),
            f"expected {n} integers")

D = [1, 2, 4, 8, 7, 14, 28, 56]

def width(N, c):
    return N // gcd(N, c*c)

def step(N, c, d):
    num = width(N, c)*gcd(c, d)**2
    require(num % d == 0, "nonintegral eta step")
    return num // d

def orders(N, r, cusps):
    ans = []
    for c in cusps:
        t = sum(v*step(N, c, d) for d,v in zip(D, r))
        require(t % 24 == 0, "nonintegral order")
        ans.append(t//24)
    return ans

def modular(N, r, k, two, seven):
    vector(r, 4 if N == 8 else 8)
    require(sum(r) == 2*k, "weight")
    for idx in (D, [N//d for d in D]):
        require(sum(x*y for x,y in zip(idx,r)) % 24 == 0, "Newman criterion")
    v2 = sum((j%4)*x for j,x in enumerate(r))
    require(v2 % 2 == 0 and (two is None or v2 == two), "2 exponent")
    require(sum(r[4:]) == seven, "7 exponent")

def curve(N, genus):
    # N = 8 or 56. No elliptic points, by reduction mod 4 and 2.
    require(N % 4 == 0 and all((x*x+1)%4 for x in range(4))
            and all((x*x+x+1)%2 for x in range(2)), "elliptic points")
    ds = [d for d in range(1,N+1) if N%d == 0]
    for d in ds:
        require(gcd(d,N//d) <= 2, "cusp count")
        require(d*width(N,d) % (28 if N==56 else 4) == 0, "cusp character")
    index = sum(width(N,d) for d in ds)
    require(index == (12 if N==8 else 96) and
            12+index-6*len(ds) == 12*genus, "curve data")

def source_and_cusps(r):
    require(r == [-2,1,1,-1,2,-1,-1,1], "wrong generating function")
    modular(224,r,0,0,1)
    cs = [1,2,4,8,16,32,7,14,28,56,112,224]
    ords = orders(224,r,cs)
    require(ords == [-11,1,1,-1,-1,-1,11,-1,-1,1,1,1], "level 224 orders")
    # U4. Use the representative 1/c and map to (1+jc)/(4c).
    mins = []
    for c in D:
        bounds = []
        for j in range(4):
            g = gcd(1+j*c,4)
            d = 4*c//g
            scale = Fraction(g*g*width(56,c),4*width(224,d))
            bounds.append(scale*ords[cs.index(d)])
            if c==7 and bounds[-1] <= 0:
                require(ords[cs.index(d)] == -1 and min(step(224,d,v) for v in D)>1,
                        "possible constant at 7")
        mins.append(min(bounds))
    require(mins == [-11,Fraction(-1,2),Fraction(-1,4),Fraction(-1,4),-1,Fraction(1,2),Fraction(1,4),Fraction(1,4)],
            f"U4 bounds {mins}")
    # U7. Verify denominator classes and scaling for all branches.
    for c in D:
        for j in range(7):
            g = gcd(1+j*c,7)
            d = gcd(7*c//g,56)
            scale = Fraction(g*g*width(56,c),7*width(56,d))
            if c%7==0:
                require(d==c and scale==Fraction(1,7), "7-side")
            elif g==7:
                require(d==c and scale==7, "pole branch")
            else:
                require(d==7*c and scale==1, "other branch")

# Coefficients of a product of f_d^r via its logarithmic derivative.
def series(pairs, n):
    sums = [0]*(n+1)
    for d,r in pairs:
        for h in range(d,n+1,d):
            for m in range(h,n+1,h):
                sums[m] -= r*h
    v = [1]
    for j in range(1,n+1):
        t = sum(sums[h]*v[j-h] for h in range(1,j+1))
        require(t%j == 0, "Euler recurrence inexact")
        v.append(t//j)
    return v

def mul(f,g):
    h = [0]*(len(f)+len(g)-1)
    for j,x in enumerate(f):
        for k,y in enumerate(g):
            h[j+k] += x*y
    return h

def polynomial(*pairs):
    f = [1]
    for base,n in pairs:
        require(n>=0, "negative polynomial exponent")
        for _ in range(n):
            f = mul(f,base)
    require(len(f)<=6, "degree exceeds five")
    return f+[0]*(6-len(f))

def determinant(rows):
    total = 0
    for p in permutations(range(6)):
        sign = (-1)**sum(x>y for i,x in enumerate(p) for y in p[i+1:])
        total += sign*prod(rows[i][j] for i,j in enumerate(p))
    require(total%7, "singular polynomial basis mod 7")
    return total

def check_tame(tame):
    require(len(tame)==4, "tame size")
    for j,r in enumerate(tame):
        modular(8,r,1,None,0)
        require(orders(8,r,D[:4]) == [int(j==k) for k in range(4)],"tame divisor")
    require([r[0] for r in tame]==[4,-4,0,0], "linear coefficients")
    T,_,_,L = tame
    # E6/T^6 in powers of L/T, as an identity modulo 7.
    H = [1,3,6,0,4,1,6]
    s = [0]*7
    for j,c in enumerate(H):
        r = [(6-j)*u+j*v for u,v in zip(T,L)]
        for n,x in enumerate(series(zip(D,r),6-j)):
            s[n+j] += c*x
    require([x%7 for x in s]==[1]+[0]*6, "E6 polynomial")

def check_basis(data):
    z = data['step']
    modular(56,z,0,0,2)
    T = data['tame'][0]
    require(z==[-v for v in T]+T and orders(56,z,D)==[-6,0,0,0,6,0,0,0],
            "incorrect step quotient")
    require(len(data['basis'])==6, "basis size")
    ps,qs = [],[]
    for row in data['basis']:
        require(set(row)=={'r','e','A','C'}, "basis fields")
        r,e,A,C = (row[x] for x in ('r','e','A','C'))
        require(type(e) is int and e>=0, "normalization")
        modular(56,r,0,2*e,3)
        vector(A,4)
        vector(C,4)
        require(orders(56,r,D)==C+A and sum(A)==9 and sum(C)==-9
                and min(A)>=1 and min(C[1:])>=0 and C[0]>=-14,"basis divisor")
        # Exact exponent reconstruction on the two sides after Frobenius.
        for v,div in [(r,A),(r[::-1],C[::-1])]:
            for i in range(4):
                require(v[i]+7*v[i+4]==sum(d*t[i] for d,t in zip(div,data['tame'])),
                        "reduction exponents")
        ps.append(polynomial(([1,8],A[1]-1),([1,4],A[2]-1),([0,1],A[3]-1)))
        qs.append(polynomial(([4,1],C[1]),([8,1],C[2]),([0,1],C[3])))
    dp,dq = determinant(ps),determinant(qs)
    require((dp,dq)==(640,8),"determinants differ from the proof")
    print("det(P), det(Q) =",dp,dq)

def check_initial(data):
    # Compare the supplied witness directly. No solving linear equations.
    c = data["twice"]
    require(len(c)==12, "initial block count")
    lhs = [0]*81
    for a,coeffs in enumerate(c):
        vector(coeffs,6)
        for value,row in zip(coeffs,data['basis']):
            require((value*7**a)%7**(1+(a+1)//2)==0, "initial valuation")
            r = [x+a*y for x,y in zip(row['r'],data['step'])]
            m = -orders(56,r,[1])[0]
            require(9<=m<=80,"initial pole range")
            v = series([(56//d,x) for d,x in zip(D,r)],m-9)
            for j,x in enumerate(v):
                lhs[m-j] += value*x
    rhs = [0]*81
    for j,x in enumerate(series([(7*(224//d),v) for d,v in zip(D,data['source'])],68)):
        rhs[77-j]=2*x
    require([(i,x) for i,x in enumerate(rhs) if x]==[(49,-2),(77,2)],"initial source")
    for d in range(9,81):
        require(lhs[d]==rhs[d], f"principal part mismatch at pole order {d}")
    print("72 principal coefficients and initial divisibilities verified")

def direct_audit(data):
    # Extra cross-check of the normalization, independent of the pole calculation.
    n = 24
    counts = [1]+[0]*(28*n-1)
    for d in range(1,len(counts)):
        if d%7 == 0:
            continue
        for m in range(d,len(counts)):
            counts[m] += counts[m-d]
        if d%4:
            for m in range(len(counts)-1,d-1,-1):
                counts[m] += counts[m-d]
    require(counts[:12]==[1,2,4,8,13,22,36,54,82,122,176,254], "OEIS query terms")
    result = [0]*(n+1)
    for a,coeffs in enumerate(data["twice"]):
        for value,row in zip(coeffs,data['basis']):
            r = [x+a*y for x,y in zip(row['r'],data['step'])]
            start = row['A'][3]
            for m,x in enumerate(series(zip(D,r),n-start),start):
                result[m] += (2**row['e'])*7**a*value*x
    require(result[1:]==[8*counts[28*m-1] for m in range(1,n+1)], "direct audit")
    print("initial identity also agrees with 24 direct overpartition counts")

def check_clearing(data):
    # Check the denominator choice used for the independent Lean comparison.
    shift = [3,2,25,1,2,2,0,54]
    def size(exponents):
        require(min(exponents)>=0,"negative exponent after clearing")
        return 2**sum((71//d)*x for x,d in zip(exponents,D))
    h = 4*size(shift)
    for a,v in enumerate(data["twice"]):
        for x,row in zip(v,data['basis']):
            rev = [t+a*z for t,z in zip(row['r'],data['step'])][::-1]
            h += abs(x)*size([t+y for t,y in zip(rev,shift)])
    require(h<2**1024,"bound for packed comparison")
    print("nonnegative exponents and packing bound verified")

def check(path):
    data = json.loads(Path(path).read_text())
    require(set(data)=={'source','tame','step','basis','twice'}, "top-level fields")
    curve(8,0)
    curve(56,5)
    source_and_cusps(data['source'])
    check_tame(data['tame'])
    check_basis(data)
    check_initial(data)
    direct_audit(data)
    check_clearing(data)
    print("PASS")

if __name__ == '__main__':
    try:
        check(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name("certificate.json"))
    except (ValueError, KeyError, IndexError, TypeError) as err:
        sys.exit("REJECT: "+str(err))
