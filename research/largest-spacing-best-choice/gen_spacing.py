"""Propose spacing cuts by numerical quadrature and interpolation."""
from decimal import Decimal as R, getcontext
from math import comb
from bisect import bisect_right

def rule(n):
    # Midpoints of n equal subdivisions, Lagrange weights.
    nodes=[R(2*i+1)/(2*n) for i in range(n)]
    weights=[]
    for x in nodes:
        a=[R(1)]
        for y in nodes:
            if x!=y:
                a=[(p-q*y)/(x-y) for p,q in zip([0]+a,a+[0])]
        weights.append(sum(t/(j+1) for j,t in enumerate(a)))
    return nodes,weights

def build(n,old,knots,cut):
    # n draws remaining in the function to be built.
    def win(x):
        if x>=1:return R(1)
        if n==2:return R(0)
        return sum((-1)**j*comb(n-1,j)*max(0,1-j*x)**(n-2)
                   for j in range(n) if j*x<1)
    # After substituting z/(1-z) for the record, all old knots move.
    fixed=sorted({R(0),R(1),cut}|{x/(1+x) for x in knots}|
                 {R(1)/k for k in range(2,n+1)})
    points,w=rule(n-1)
    def direct(r):
        # z is the first draw. Below r the next argument is r/(1-z).
        boundaries=sorted(set([R(0),r]+[z for z in fixed if z>=r]+
                              [1-r/a for a in knots if a>r and 0<1-r/a<r]))
        v=0
        for a,b in zip(boundaries,boundaries[1:]):
            for pt,wt in zip(points,w):
                z=a+(b-a)*pt
                if z<r: f=old(r/(1-z))
                elif z<cut: f=old(z/(1-z))
                else: f=win(z/(1-z))
                v+=f*(n-1)*(1-z)**(n-2)*wt*(b-a)
        return v
    mesh=sorted(set(knots+fixed))
    # Merge decimal versions of coincident knots.
    mesh=[x for i,x in enumerate(mesh) if not i or x-mesh[i-1]>R('1e-75')]
    nodes=rule(n)[0]
    pieces=[]
    for a,b in zip(mesh,mesh[1:]):
        row=[direct(a+(b-a)*z) for z in nodes]
        coef=[]
        for k in range(n):
            coef.append(row[0])
            row=[(y-x)*n/(k+1) for x,y in zip(row,row[1:])]
        pieces.append(coef)
    def lookup(x):
        if x>=1:return R(0)
        i=bisect_right(mesh,x)-1
        u=(x-mesh[i])/(mesh[i+1]-mesh[i])
        v=R(0)
        for k in reversed(range(n)):
            v=pieces[i][k]+v*(u-nodes[k])
        return v
    return lookup,mesh

def make(N):
    getcontext().prec=100
    f=lambda x: R(int(x<1))
    mesh=[R(0),R(1)]
    values=[10**15]
    cuts=[]
    for m in range(1,N):
        a,b=R(0),R(1)
        for _ in range(105):
            x=(a+b)/2
            cdf=0 if m==1 else sum((-1)**j*comb(m,j)*(1-j*x)**(m-1)
                                    for j in range(m+1) if j*x<1)
            if cdf<f(x): a=x
            else: b=x
        t=round(b/(1+b)*10**24)
        cuts.append(t)
        f,mesh=build(m+1,f,mesh,R(t)/10**24)
        values.append(round(f(R(0))*10**15))
    return dict(cuts=cuts,values=values)
