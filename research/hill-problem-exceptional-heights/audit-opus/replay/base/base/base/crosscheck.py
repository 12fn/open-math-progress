"""Independent check of the interpolation and spectral part, using dyadic boxes."""
import sys
sys.dont_write_bytecode = True
from fractions import Fraction as Q
from math import factorial
from base.verify import (interval, zero, unit, horner, add, minus, sub, times,
                         scale, divide, square, sqrt, total, negative, plus,
                         product, trace, cross, check_range, test, D)

grid = range(-21,22,6)


def weights():
    # Exact inverse of the 16 by 16 Hermite evaluation matrix in u = 2000h-850.
    rows = []
    for x in grid:
        rows += [[x**k for k in range(16)], [0]+[2000*k*x**(k-1) for k in range(1,16)]]
    A = [list(map(Q,r))+[Q(i==j) for j in range(16)] for i,r in enumerate(rows)]
    for j in range(16):
        i = next(i for i in range(j,16) if A[i][j])
        A[i],A[j] = A[j],A[i]
        v = A[j][j]
        A[j] = [y/v for y in A[j]]
        for i in range(16):
            if i != j:
                A[i] = [y-A[i][j]*x for x,y in zip(A[j],A[i])]
    inv = [r[16:] for r in A]
    for i in range(16):
        for j in range(16):
            test(sum(rows[i][k]*inv[k][j] for k in range(16)) == int(i==j),"inverse")
    return inv


def coefficients():
    with open("samples.txt") as f:
        rows = [list(map(int,line.split())) for line in f]
    test([r[0] for r in rows] == [850+i for i in grid], "nodes")
    test(all(len(r) == 33 for r in rows),"width")
    inv = weights()
    def rounded(a,b):
        return (a.numerator*D//a.denominator,-((-b.numerator*D)//b.denominator))
    def entry(j):
        obs = [r[i] for r in rows for i in (1+j,17+j)]
        out = []
        for weights_row in inv:
            center = sum(x*y for x,y in zip(weights_row,obs))/10**19
            err = sum(map(abs,weights_row))/10**19
            out.append(rounded(center-err,center+err))
        result = [out]
        for _ in range(2):
            result.append([scale(2000*k,x) for k,x in enumerate(result[-1]) if k])
        return result
    return [entry(j) for j in range(16)]


def remainder(i):
    e = 3000 * 5**16 * factorial(16) * Q(21,1000)**(16-i) / factorial(16-i)
    return interval(-e.numerator,e.numerator,e.denominator)


# Reversing the symplectic inverse gives G = K F^T K, K=R J0, K^2=I.
K = [[interval(x) for x in row] for row in
     [[0,0,1,0],[0,0,0,-1],[1,0,0,0],[0,-1,0,0]]]


def reverse_transfer(F):
    return product(K, product(list(zip(*F)), K))


def matrices(polys,u):
    def matrix(k):
        rem = remainder(k)
        return [[add(horner(polys[4*i+j][k],u),rem) for j in range(4)] for i in range(4)]
    F,f,ff = (matrix(i) for i in range(3))
    G,g,gg = map(reverse_transfer,(F,f,ff))
    M = negative(product(G,F))
    N = negative(product(F,G))
    m = negative(plus(product(g,F),product(G,f)))
    mid = product(g,f)
    mm = negative(plus(plus(product(gg,F),product(G,ff)),plus(mid,mid)))
    return M,m,mm,N


def modes(M,m,mm):
    # Differentiate s^2 - l s + d = 0 twice.
    l,dl,ddl = map(trace,(M,m,mm))
    d = cross(M,M)
    dd = add(cross(m,M),cross(M,m))
    ddd = total([cross(mm,M),cross(M,mm),scale(2,cross(m,m))])
    gap = sqrt(sub(square(l),scale(4,d)))
    def mode(signed_gap):
        s = divide(add(l,signed_gap),interval(2))
        ds = divide(sub(times(dl,s),dd),signed_gap)
        rhs = sub(add(times(ddl,s),scale(2,times(sub(dl,ds),ds))),ddd)
        return s, ds, divide(rhs,signed_gap)
    return mode(minus(gap)),mode(gap)


def compute(polys,u):
    M,m,mm,N = matrices(polys,u)
    (s,ds,d2s),(t,dt,d2t) = modes(M,m,mm)
    def angle(z,dz,ddz):
        # First two derivatives of arccos z, without 1/(2 pi).
        w = sqrt(sub(unit,square(z)))
        first = divide(minus(dz),w)
        second = divide(minus(add(ddz,times(z,square(first)))),w)
        return first,second
    x,xx = angle(s,ds,d2s)
    y,yy = angle(t,dt,d2t)
    slope = divide(y,x)
    curv = times(interval(42,44,7),divide(sub(yy,times(slope,xx)),square(x)))
    for A,i,lo,hi in [(M,0,21,23),(M,1,-34,-32),(N,0,12,14),(N,1,-20,-19)]:
        b = A[i][3-i]
        test(b[1]<0 if i==0 else b[0]>0,"off diagonal")
        check_range(divide(sub(s,A[i][i]),b),lo,hi,10,"slope")
    return s,t,ds,dt,slope,curv


def run():
    polys = coefficients()
    size = 16800
    for i in range(size):
        left = -21*size+42*i
        output = compute(polys,interval(left,left+42,size))
        for name,box,(lo,hi) in zip(["sigma","tau","ds","dt","ratio","curvature"],output,
               [(680,740),(900,920),(-2600,-2200),(-380,-350),(239,279),(-3600,-2800)],strict=True):
            check_range(box,lo,hi,1000,name)
    check_range(compute(polys,interval(-21))[0],731,740,1000,"left")
    check_range(compute(polys,interval(21))[0],680,683,1000,"right")
    root = sqrt(interval(1,den=2))
    test(compute(polys,interval(3432,den=5000))[0][0]>root[1],"center left")
    test(compute(polys,interval(3433,den=5000))[0][1]<root[0],"center right")
    for j in range(34320,34330):
        _,t,_,_,slope,_ = compute(polys,interval(j,j+1,50000))
        check_range(t,907370,907372,10**6,"center tau")
        check_range(slope,258,259,1000,"center ratio")
    print("PASS dyadic cross-check",size,"cells")


if __name__ == "__main__":
    run()
