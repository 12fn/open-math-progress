"""Exact rational checks of the constants in the paper (Python 3, no packages).

Used in the paper: the enclosure of pi, the two Taylor remainders, L(120)/120 > 7/5,
the average bound 137/100 and the kernel ratio 6/5. The checks marked "not used"
belong to an older, weaker argument that worked only from n = 473 on.
"""
from fractions import Fraction as Q
from math import factorial

def check(ok):
    if not ok:
        raise ArithmeticError("bound failed")

def atan_bounds(n):
    # Even number of alternating terms, starting with a positive term.
    v=sum(Q((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(20))
    return v,v+Q(1,41*n**41)

a,b=atan_bounds(5)
c,d=atan_bounds(239)
P=1811004864519280710
U=2**59
lo,hi=Q(P,U),Q(P+1,U)
check(lo < 16*a-4*d < 16*b-4*c < hi)
check(Q(8,5)**26*U < factorial(26))
check(Q(8,5)**27*U < factorial(27))

# On [0,pi/2] use absolute Taylor error through degree 25 plus
# the Lipschitz error for substituting lo for pi. Round out to 10^-15.
D=10**15
def sinpi(i,n):
    x=lo*Q(min(i,n-i),n)
    v=sum((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(13))
    k=int(v*D)
    return Q(k-1,D),Q(k+2,D)

def sums(n):
    pairs=[sinpi(i,n) for i in range(1,n)]
    Smin=sum(1/b for a,b in pairs)/(4*n)
    Smax=sum(1/a for a,b in pairs)/(4*n)
    Lmin=sum(2/b-b for a,b in pairs)/(4*n)
    return Smin,Smax,Lmin

check(sums(472)[1]<1)  # not used
check(sums(473)[0]>1)  # not used
check(sums(120)[2]>Q(7,5))  # L(120)/120 > 1.40
# Not used. For n>=473, L/n-S/n >= S/n - 1/(2 pi), since cot(pi/(2n))<2n/pi.
check(1-Q(1,2)/lo > Q(6,5)*Q(69,100))

# Upper bounds for the average of max_theta (u*sin^2(theta)
# + v*(alpha-theta)*sin(theta)), for 0<=alpha<=pi.
def average(u,v):
    M,J=32,64
    grid=[sinpi(j,2*J) for j in range(J+1)]
    def supremum(i):
        values=[]
        for j,(a,b) in enumerate(grid):
            t=Q(i,M)-Q(j,2*J)
            values.append(u*b*b+v*t*(hi*b if t>=0 else lo*a))
        # |second derivative| <= 2u + v(2+pi) <= 9.
        check(2*u+v*(2+hi)<9)
        return max(values)+9*(hi/(2*J))**2/8
    return sum(supremum(i)*(1 if i in (0,M) else 2) for i in range(M+1))/(2*M)
check(average(0,Q(1))<Q(69,100))  # not used
check(average(1,Q(6,5))<Q(137,100))  # the average bound
# |cos t| (2+sin^2 t)/(2-sin^2 t) <= 6/5
for i in range(256):
    a,b=Q(i,256),Q(i+1,256)
    check(5*b*(3-a*a) < 6*(1+a*a))
print("PASS pi, Taylor remainders, polygon sums, both averages, kernel ratio")
