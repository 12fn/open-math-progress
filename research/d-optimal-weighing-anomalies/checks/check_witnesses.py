"""Check the binary certificates and key finite ingredients of the general proof."""
from fractions import Fraction as Q
from math import prod
from pathlib import Path
import json
if not __debug__: raise SystemExit("run without -O and without PYTHONOPTIMIZE")

def determinant(A):
    # Leibniz expansion by subsets of used columns, preserving row order
    dp={0:1}
    for row in A:
        next_dp={}
        for mask,value in dp.items():
            for i,x in enumerate(row):
                if mask>>i&1:continue
                new=mask|(1<<i)
                sign=(-1)**((mask>>i).bit_count())
                next_dp[new]=next_dp.get(new,0)+sign*x*value
        dp=next_dp
    return dp[(1<<len(A))-1]

def gram(X):
    cols=list(zip(*X))
    return [[sum(x*y for x,y in zip(a,b)) for a in cols] for b in cols]

def finite():
    data=json.loads(Path(__file__).with_name('binary.json').read_text())
    for n,m in [(7,10),(7,11),(7,12),(7,18)]+[(11,m) for m in (15,16,18,19,20,25,26,27,30,31,37)]:
        rows=data[f'{n},{m}']
        assert len(rows)==m and all(len(row)==n and set(row)<={'0','1'} for row in rows)
        A=gram([list(map(int,row)) for row in rows])
        t,r=divmod(m,n)
        if n==7:P=1024*(t+1)**r*t**(7-r)
        else:
            shifts={3:[-4]+[8]*5+[0]*5,4:[8]*6+[0]*5,5:[12]+[8]*6+[0]*4,
                    7:[4]*6+[12]*5,8:[16]+[4]*5+[12]*5,9:[4]*4+[12]*5+[16]*2}
            P,rem=divmod(12*prod(12*t+x for x in shifts[r]),4**11)
            assert rem==0
        det=determinant(A)
        assert det>P
        print(f'n={n} m={m} t={t} r={r}: determinant {det} beats P={P}')
        if (n,m)==(7,18):
            assert A==[[9 if i==j==6 else 5 if 6 in (i,j) else 11 if i==j else 6 for i in range(7)] for j in range(7)]

def hadamard(order):
    # order 2^i or 12*2^i, rows with entries 1 and -1, first row and column ones
    if order==1:return [[1]]
    if order==12:
        square={x*x%11 for x in range(1,11)}
        chi=[0]+[1 if x in square else -1 for x in range(1,11)]
        H=[[1]*12]+[[1]+[chi[(x-y)%11]-(x==y) for y in range(11)] for x in range(11)]
        return [[x*row[0] for x in row] for row in H]
    H=hadamard(order//2)
    return [row+row for row in H]+[row+[-x for x in row] for row in H]

def truncated():
    # The design of "One block of weighings", for p=2..12
    for p in range(2,13):
        a=1
        while 2*a<=p:a*=2
        u=3*a//2 if 2*p<3*a else 2*a
        n,d=4*p-1,u-p
        X=[[int(x<0) for x in row[1:n+1]] for row in hadamard(4*u)[1:]]
        assert len(X)==n+4*d<2*n
        assert gram(X)==[[u*(1+(i==j)) for j in range(n)] for i in range(n)]
        det=4*p*u**n
        if d==1:
            # the graph in P is a perfect matching on 4p vertices
            P=4*(u*u-1)**(2*p)
            assert det>P
            print(f'truncated Hadamard design n={n} m={n+4*d}: determinant {det} beats P={P}')
        if n<=11:assert determinant(gram(X))==det
    print('truncated Hadamard designs: Gram matrix u(I+J) for p=2..12')

def seed():
    b=[1]*5+[-1]*5
    rows=[b,b]
    for x,y,a in [(2,1,0),(2,1,0),(1,2,2),(1,2,-2),(1,1,0)]:
        row=[1 if j%5 in (x,5-x) else -1 for j in range(5)]
        row+=[-1 if (j-a)%5 in (y,5-y) else 1 for j in range(5)]
        for _ in range(5):
            rows.append(row)
            row=row[1:5]+row[:1]+row[6:]+row[5:6]
    assert all(sum(row)==0 for row in rows)
    assert gram(rows)==[[27 if i==j else -3 if i//5!=j//5 else -5 if (i-j)%5 in (1,4) else -1
                          for i in range(10)] for j in range(10)]
    # Verify the degree, traces and matching of the graph without large arrays
    h=4
    def mate(i):
        k,b=divmod(i,h)
        if b<h//2:return ((k+2)%5)*h+b+h//2
        return ((k-2)%5)*h+b-h//2
    A=[[int((i//h-j//h)%5 in (1,4) or mate(i)==j) for i in range(5*h)] for j in range(5*h)]
    sq=gram(A)
    assert sum(x*y for r,s in zip(A,sq) for x,y in zip(r,s))==15*h*h
    assert sum(x*x for r in sq for x in r)<=30*h**4+20*h**3+60*h*h+5*h
    # Check explicit endpoint and compact Hadamard order certificate for h=65536
    h=65536
    t=h//32
    d=2*h+1
    z=5*h//2*t+d
    assert Q(d,z)<Q(1,1000) and Q(5*z,h*h)<Q(2,5)
    assert (30+Q(20,h)+Q(60,h*h)+Q(5,h**3))/(4*(1-Q(d,z)))<Q(38,5)
    orders=[(1,13),(4,11),(16,11),(32,9)]
    W=0
    for f,b in orders:
        assert f>0 and not f&(f-1) and b%2==1
        assert f*(3**b+1)>=5*h
        W+=f*(3**b+1)
    assert W<=5*h*24+4 and (5*h*24+4-W)%(8*h)==0 and t-2>=24
    print("seed Gram, graph traces, scalar bounds and sample orders verified")

def persistence():
    for p in (164023,294731):
        assert p%4==3 and 544**2>p and all(p%d for d in range(2,544))
    H=16384
    assert 164024+294732==28*H+4 and 164024>=10*H
    a=Q(1,H)
    assert (30+60*a**2+5*a**3)/4<Q(7501,1000)
    assert 100+60*a+450*a*a+150*a**4+5*a**5<101
    for L,U,limits in [(7,27,(17,287,93)),(27,Q(5*H,128)+3,(393,75,2))]:
        costs=[(30*a+5*a*a)*U/3,(10+150*a+100*a**3+5*a**4)/(5*L),
               101*(2+a)/(7*L**3*(1-((2+a)/L)**2))]
        assert all(1000*x<y for x,y in zip(costs,limits)) and 7501+sum(limits)<8000
    print('intermediate persistence orders and bounds verified')

if __name__=='__main__':
    finite()
    truncated()
    seed()
    persistence()
