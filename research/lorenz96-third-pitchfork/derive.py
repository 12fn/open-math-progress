"""Exploration only. Interpolate scaled characteristic coefficients and
evaluate the reduced derivatives using exact elimination at one parameter."""
from fractions import Fraction as Q

class K:
    def __init__(self,a=0,b=0,c=0,d=0):
        self.v=tuple(map(Q,(a,b,c,d)))
    def __add__(self,y):
        if not isinstance(y,K): y=K(y)
        return K(*(a+b for a,b in zip(self.v,y.v)))
    __radd__=__add__
    def __neg__(self):return K(*(-a for a in self.v))
    def __sub__(self,y):return self+-y
    def __rsub__(self,y):return y+-self
    def __mul__(self,y):
        if not isinstance(y,K):return K(*(a*y for a in self.v))
        a,b,c,d=self.v
        f,g,h,i=y.v
        p=c*h+D*d*i
        q=c*i+d*h
        return K(a*f+D*b*g+H*(D*p+D*(t-1)*q),
                 a*g+b*f+H*(D*q+(t-1)*p),
                 a*h+c*f+D*(b*i+d*g),a*i+d*f+b*h+c*g)
    __rmul__=__mul__
    def rat(self):
        a,b,c,d=self.v
        assert b==c==d==0
        return a
    def inv(self):
        a,b,c,d=self.v
        u=K(a,b,-c,-d)
        a,b,_,_= (self*u).v
        v=u*K(a,-b)
        return v*(1/(self*v).rat())
    def __repr__(self):return ','.join(map(str,self.v))
def data(s):
    global t,D,H
    t=Q(s)
    D=(t-1)**2+1
    H=(t+1)/(2*(t-2))
    e=K(0,1)
    a,b=(t+e)*Q(1,2),(t-e)*Q(1,2)
    x=K(0,0,1)
    y=(1-t+e)*x
    return [a+x,b+y,a-x,b-y]
def bil(x,y,sign):
    return [x[i-1]*(sign if i==0 else 1)*(y[(i+1)%4]*(sign if i==3 else 1)-y[i-2]*(sign if i<2 else 1)) for i in range(4)]
def lin(x,s): # x symmetric
    def col(y):
        a=bil(x,y,s)
        a[0]*=s
        b=bil(y,x,1)
        b[0]*=s
        return [i+j-k for i,j,k in zip(a,b,y)]
    return list(zip(*(col(y) for y in eye)))
eye=[[K(int(i==j)) for j in range(4)] for i in range(4)]
def mul(a,b):return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]
def char(a):
    b=eye
    cs=[Q(1)]
    for n in range(1,5):
        if n==4: adj=b
        b=mul(a,b)
        u=-sum(b[i][i] for i in range(4)).rat()/n
        cs.append(u)
        b=[[(x+u if i==j else x) for j,x in enumerate(row)] for i,row in enumerate(b)]
    return cs,adj
def interp(l):
    p=[0]*len(l)
    w=[1]
    for j in range(len(l)):
        for k,c in enumerate(w):p[k]+=l[0]*c
        w=[((w[i] if i<len(w) else 0)*(j+2)+(w[i-1] if i else 0))*Q(-1,j+1) for i in range(len(w)+1)]
        l=[b-a for a,b in zip(l,l[1:])]
    return ' '.join(map(str,p))
for s in [1,-1]:
    tab=[]
    for j in range(9):
        z=data(-j-2)
        c,adj=char(lin(z,s))
        tab.append([a*(t-2)**(k//2) for k,a in enumerate(c)])
    print(s,[interp(a) for a in zip(*tab)])
z=data(-3)
A=lin(z,1)
B=lin(z,-1)
ca,U=char(A)
cb,V=char(B)
print(z,ca,cb,V)
def solve(b):return [sum(v*w for v,w in zip(r,b))*(1/ca[-1]) for r in U]
def coef(u):
    db=lin(u,-1)
    return (sum(mul(V,db)[i][i] for i in range(4))+cb[-2]).rat()/cb[-2]
C=mul(V,list(zip(*V)))
norm=sum(C[i][i] for i in range(4)).rat()
q=[sum(row) for row in zip(*(bil(y,y,-1) for y in zip(*V)))]
w=solve([a*(1/norm) for a in q])
print('norm',norm,'w',w,'alpha',coef(solve([1]*4)),'beta',coef(w))
from math import lcm
def show(xs):
    d=lcm(*(q.denominator for x in xs for q in x.v))
    print(d,[[int(d*q) for q in x.v] for x in xs])
for vec in ([r[0]*V[0][0].inv() for r in V],[a*(1/cb[-2]) for a in V[0]],solve([1]*4),w):
    show(vec)
