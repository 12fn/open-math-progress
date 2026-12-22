"""Exact fixed-rectangle certificate, using integer polynomial expansions."""
from math import comb
from check import radial, resultant, require, val

# Row i, column j is [s^i L^j] Q. Verify before use.
arrays = [
    [[-432,32,0,0], [-1296,1944,-128,0], [-972,-12372,545,0],
     [432,22140,-776,-4], [648,-14880,248,12], [0,3780,184,-12],
     [-108,-212,-100,4]],
    [[-432,32,0,0], [-3888,3960,-256,0], [-8748,-45684,2113,0],
     [11664,166752,-6478,-8], [52488,-256608,8361,48],
     [0,157464,-3240,-96], [-78732,-20412,-864,64]]
]

def coefficient(i, n, a, b, u):
    """Coefficient of X^u in (a+bX)^i (1+X)^(n-i)."""
    return sum(comb(i,m)*b**m*a**(i-m)*comb(n-i,u-m)
               for m in range(min(i,u)+1))

for k, matrix in enumerate(arrays, 1):
    # Each row of the Sylvester matrix has degree <= 1 in each
    # variable, so the determinant has degree <= 7 in each.
    for s in range(1,9):
        for L in range(1,9):
            q = val([val(row,L) for row in matrix],s)
            require(resultant(radial(k,s,L)) == k*s*L**2*q, 'Q identity')
    count = 0
    for a,b in [(3,5),(5,20)]:
        for c,d in [(0,8),(8,10),(10,27)]:
            for u in range(7):
                for v in range(4):
                    total = sum(matrix[i][j]*60**(6-i)
                                * coefficient(i,6,a,b,u)
                                * coefficient(j,3,c,d,v)
                                for i in range(7) for j in range(4))
                    require(total < 0, (k,a,c,u,v,total))
                    count += 1
    print('k =',k,'resultant identity verified,', count,'negative coefficients')
