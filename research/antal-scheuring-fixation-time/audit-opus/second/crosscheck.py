"""A separate rational linear solve for the two hitting events and moments."""
from fractions import Fraction as Q
from itertools import product
from verify import solve

def linear(M,b):
    a=[row+[v] for row,v in zip(M,b)]
    for i,r in enumerate(a):
        assert r[i]
        r[:]=[v/r[i] for v in r]
        for j,row in enumerate(a):
            if j!=i and row[i]:
                row[:]=[x-row[i]*y for x,y in zip(row,r)]
    return [r[-1] for r in a]

def check(N,pay):
    a,b,c,d=pay
    n=N-1
    M=[[Q(0)]*n for i in range(n)]
    yes=[Q(0)]*n
    no=yes[:]
    for j in range(n):
        i=j+1
        # Use the average payoff of each individual.
        A=i*Q(a*j+b*(N-i),n)
        B=(N-i)*Q(c*i+d*(n-i),n)
        up=A/(A+B)*Q(N-i,N)
        dn=B/(A+B)*Q(i,N)
        M[j][j]=up+dn
        if j: M[j][j-1]=-dn
        else: no[j]=dn
        if i<n: M[j][j+1]=-up
        else: yes[j]=up
    h,k=linear(M,yes),linear(M,no)
    v,w=linear(M,h),linear(M,k)
    assert all(x+y==1 for x,y in zip(h,k))
    X,Y,Z,D,_,_=solve(N,pay)
    assert h[0]==Q(X,D*N) and k[-1]==Q(Y,D*N)
    T=v[0]/h[0]
    assert T==w[-1]/k[-1]==Q(Z*N*n,D)
    if a>c and d>b and N>=3:
        assert T<N*n
    if h[0]*N>1 and k[-1]*N>1:
        assert T>N*n
    if N==4:
        # Test the exact identity used in the N=4 hand proof.
        p,x,y,s=[h[0],h[1]-h[0],h[2]-h[1],k[-1]]
        z=(x+y)/2
        G=5*z*(x-y)**2/(4*x*y)
        G+=(p-z)*(Q(5,6)*((y+z)/x+z/y)-Q(7,6))
        G+=(s-z)*(Q(5,6)*((x+p)/y+p/x)-Q(7,6))
        assert G==T/4-3

count=0
for N in range(2,11):
    for pay in product(range(5),range(1,5),range(1,5),range(5)):
        check(N,pay)
        count+=1
    print(N,'passed 400 games')
check(5,(0,2,7,0))
print(count,'grid games and the converse example passed')
