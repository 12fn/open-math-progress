"""Standalone, integer-only verification. Run with Python 3.9 or newer."""
from math import factorial, lcm, comb
from pathlib import Path
import sys

Q = 10**32
N = 1050
C = lcm(*range(1,N+1))
# k and k-1 are coprime.

def require(condition, message):
    if not condition:
        raise ValueError(message)

def check_sign(r, a, direction):
    N = max(300, 4*r+200)
    # C times the difference of conditional payoffs, at a fixed horizon.
    def reward(skip,k):
        if skip>=k:
            return 0
        if skip==0:
            return C if k==1 else 2*C//k
        return C//(k*(k-1))*2*skip*(k-skip)
    require(0<a<(N+2)*Q, 'tail ratio')
    total=0
    power=1
    for k in range(1,N+1):
        power *= a
        gap=reward(r,k)-reward(0 if r==2 else r-1,k)
        total=total*k*Q + power*gap
    # Units C*N!*Q^N. Bound ALL omitted mass times C in the same scale.
    require(direction*total*(N+1)*((N+2)*Q-a) > C*power*a*(N+2),
            f'wrong or inconclusive sign at {a}/{Q} for switch {r}')

def polynomial(z,direction,coeffs,bound):
    # Evaluate z^(6*9) * (direction*x^10*truncated_difference - 10^9)
    q=z**6
    p=z**7+sum(v*z**(5-i) for i,v in enumerate(coeffs))+direction*bound
    return (direction*sum((n+1-(z-2)*n)*factorial(n)*p**(9-n)*q**n
                          for n in range(10)) - 10**9*q**9)

def verify_enclosure(path):
    data=list(map(int,Path(path).read_text().split()))
    require(len(data)==6 and min(data)>0,'enclosure format')
    coeffs,bound=data[:-1],data[-1]
    require(coeffs[0]==4 and 4*400**5>bound,'lower test point')
    require(sum(v*400**(5-i) for i,v in enumerate(coeffs))+bound<400**6,
            'upper test point')
    for direction in [-1,1]:
        column=[polynomial(z,direction,coeffs,bound) for z in range(400,464)]
        require(column[0]>0,'constant coefficient')
        while column:
            require(column[0]>=0,'Newton coefficient')
            column=[v-u for u,v in zip(column,column[1:])]
    require(2*400**11*3**100<8**100,'integral remainder')
    require(400**11*3**60<10**6*8**60,'omitted mass')
    require(1000*6+700*6+245*6+343>2*1000*6,'log two')
    for m in [2,3]:
        require(4*factorial(m)*400**(5-m)*9**(m+1)>
                bound*2**m*10**(m+1),'difference remainder')
    print('PASS: Newton coefficients and error bounds')

def curvature(d):
    second={k:d[k-1]-2*d[k]+d[k+1] for k in range(3,203)}
    for k,v in second.items():
        require(v < -2 if 4<=k<=21 else v>2, 'curvature')
    for k in range(3,202):
        w=second[k+1]-second[k]
        require(w>4 if 4<=k<=26 else w < -4, 'curvature change')
    print('PASS: second and third differences through switch 203')

def auxiliary():
    # Common scale for b_j = x^j/(j! j(j-1)), with exp(-x) suppressed.
    def b(x,j):
        return x**j * (C//(j*(j-1))) * (factorial(N)//factorial(j))
    for x in [8,10,12,14,16]:
        require(sum((j-x+3)*b(x,j) for j in range(2,41))>0,'surrogate at even mean')
    require(b(18,8)>9*b(18,3)+3*b(18,4)+b(18,5),'surrogate tail')
    require(2*b(7,3)+b(7,4)>2*b(7,2),'surrogate odd sign')
    # Positive terms beyond j=40 only help at 5; at 4 their sum is below 1/1000 of a unit of b_2.
    require(sum((j-3)*b(4,j) for j in range(2,41))*1000 < -b(4,2),'first surrogate switch, lower')
    require(sum((j-3)*b(5,j) for j in range(2,41))>0,'first surrogate switch, upper')
    # Series division coefficients r_n for the mean under the full tilt.
    r=[1,-2,-4,-20,-136]
    for n in range(len(r)):
        require(sum(r[n-i]*(i+1)*factorial(i+1) for i in range(n+1))==factorial(n+1),
                'series division')
    for l in (22,23):
        top=(2*l+1)**l*factorial(l)
        bottom=factorial(2*l)*(2*l-1)*(l+2)
        require(top<bottom if l==22 else top>bottom,'single term')
    require((289+16*17+112)*285*10 > 289*2*289*11,'ratio')
    require(6*28**3>5*29**3,'growth step')
    print('PASS: surrogate comparisons and series division')

def check(path,params):
    auxiliary()
    verify_enclosure(params)
    rows=[list(map(int,line.split())) for line in Path(path).read_text().splitlines()]
    require(len(rows)==202,'coverage')
    offsets={}
    for r,row in enumerate(rows,2):
        require(len(row)==2 and row[0]==r,'row order or length')
        a=row[1]
        check_sign(r,a,-1)
        check_sign(r,a+1,1)
        t=a-(2*r+1)*Q
        require((-Q<=t and t+1<=0) if r<=7 else (0<=t and t+1<=Q),'strip')
        offsets[r]=t
    # Check each rounded decimal enclosure printed in the text.
    for l,d in [(2,483237962),(7,1499376280),(8,1703544729)]:
        require(rows[l-2][1]//(Q//10**8)==d,'quoted switch')
    for l,d in [(3,-40408921),(15,11446385)]:
        require(offsets[l]//(Q//10**8)==d,'quoted delay')
    curvature(offsets)
    # Verify the reported finite evidence by a binomial sum.
    for k,(a,b) in enumerate(zip([3,3,3,3,3,4,4,5,6,6,7,8,8,9,10,10],
                                  [7,14,20,25,30,35,40,44,49,53,57,62,66,70,74,78])):
        for l in range(3,204-k):
            t=sum((-1)**j*comb(k,j)*offsets[l+j] for j in range(k+1))
            require(t < -2**k if a<=l<=b else t>2**k,'higher difference')
    print('PASS: finite difference evidence k=0..15, 3 <= l <= 203-k')
    # The single-interval pattern stops at order 16.
    for l in range(29,36):
        t=sum((-1)**j*comb(16,j)*offsets[l+j] for j in range(17))
        require(t < -2**16 if l in (29,35) else t>2**16,'order 16 sign')
    print('PASS: order 16 has a gap in its negative entries')
    for r in range(2,203):
        u,v=offsets[r],offsets[r+1]
        require(u+1<=v if 3<=r<15 else v+1<=u,'offset comparison')
    require((2*50)**50*factorial(50)>10*50**3*factorial(100),'growth base')
    require(56**56*factorial(28)>4*28**2*factorial(56),'Lean base')
    outcomes=[]
    for m in range(1,409):
        opt=max([0]+[r for r,a in rows if a+1<=m*Q])
        if m==1:
            require(opt==0,'mean one')
        elif opt!=m//2-1:
            outcomes.append((m,opt))
    require(outcomes==[(4,0),(5,2),(7,3),(9,4),(11,5),(13,6),(15,7)],'exceptions')
    print('PASS: 202 switch brackets, offset comparisons, bases, means 1..408')
    print('exceptions',outcomes)

if __name__=='__main__':
    check(sys.argv[1] if len(sys.argv)>1 else 'switches.txt',
          sys.argv[2] if len(sys.argv)>2 else 'enclosure.txt')
