"""Exclude polynomial relations at the pole using exact integer lattices."""
from fractions import Fraction as Q
from math import isqrt

def dot(u,v):
    return sum(x*y for x,y in zip(u,v))

def gram(basis):
    n=len(basis)
    mu=[[Q(0)]*n for _ in basis]
    star=[]
    length=[]
    for i,b in enumerate(basis):
        w=list(b)
        for j in range(i):
            t=mu[i][j]=Q(dot(b,star[j]),length[j])
            w=[x-t*y for x,y in zip(w,star[j])]
        star.append(w)
        length.append(dot(w,w))
    return mu,length

def reduce_basis(basis):
    mu,L=gram(basis)
    k=1
    while k<len(basis):
        for j in reversed(range(k)):
            t=round(mu[k][j])
            if t:
                basis[k]=[x-t*y for x,y in zip(basis[k],basis[j])]
                for i in range(j):
                    mu[k][i]-=t*mu[j][i]
                mu[k][j]-=t
        h=k-1
        u=mu[k][h]
        B=L[k]+u*u*L[h]
        if 4*B>=3*L[h]:
            k+=1
            continue
        basis[k],basis[h]=basis[h],basis[k]
        mu[k][h]=v=u*L[h]/B
        L[k],L[h]=L[h]*L[k]/B,B
        for j in range(h):
            mu[h][j],mu[k][j]=mu[k][j],mu[h][j]
        for i in range(k+1,len(basis)):
            t=mu[i][k]
            mu[i][k]=mu[i][h]-u*t
            mu[i][h]=t+v*mu[i][k]
        k=max(1,h)

def check(d):
    r=Q('0.15485000383509474824221983174389361')
    scale=10**34
    # sup derivative of x^i <=1 on [0,1/2] for i>=1.
    numbers=[round(scale*r**i) for i in range(d+1)]
    basis=[[int(i==j) for j in range(d+1)]+[n] for i,n in enumerate(numbers)]
    reduce_basis(basis)
    assert all(dot(row[:-1],numbers)==row[-1] for row in basis)
    _,L=gram(basis)
    assert min(L)>0
    # Independently verify equality of covolumes.
    volume2=1
    for t in L: volume2*=t
    assert volume2==1+dot(numbers,numbers)
    # Last coordinate <= (1/2+1/10)*d*height since constant term exact.
    bound=min(L)/(d+1+Q(9,25)*d*d)
    height=isqrt((bound.numerator-1)//bound.denominator)
    assert height**2<bound
    print(d,height)
if __name__=='__main__':
    if not __debug__: raise RuntimeError('assertions required')
    for d in [1,2,3,4,5,6,8,10,12]:
        check(d)
