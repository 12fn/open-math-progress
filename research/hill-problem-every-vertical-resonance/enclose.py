from schedule import args,n,slabs,nodes,Q
from itertools import combinations_with_replacement as cwr
from math import isqrt,prod
from functools import lru_cache
from pathlib import Path
S=1<<320
def up(x,y):return -((-x)//y)
def scaled(x):
 if type(x)==int:return x*S
 return (x.numerator*S)//x.denominator
class B:
 __slots__='l','h'
 def __init__(self,l,h):
  assert l<=h
  self.l=l;self.h=h
 def norm(x):return max(-x.l,x.h)
 def sign(x):return int(x.l>0)-int(x.h<0)
 def __repr__(x):
  return '[%.9g,%.9g]'%(x.l/S,x.h/S)
 def short(x,k=6):
  a,b=(x.l*10**k)//S,up(x.h*10**k,S)
  return str((a,b))
 def __neg__(x):return B(-x.h,-x.l)
 def __add__(x,y):
  if type(y)==int:return B(x.l+y*S,x.h+y*S)
  if type(y)!=B:return NotImplemented
  return B(x.l+y.l,x.h+y.h)
 __radd__=__add__
 def __sub__(x,y):return x+(-y)
 def __rsub__(x,y):return y+(-x)
 def __mul__(x,y):
  if type(y)==int:
   if y>=0:return B(x.l*y,x.h*y)
   return B(x.h*y,x.l*y)
  if type(y)!=B:return NotImplemented
  p=(x.l*y.l,x.l*y.h,x.h*y.l,x.h*y.h)
  return B(min(p)>>320,-((-max(p))>>320))
 __rmul__=__mul__
 def inv(x):
  assert x.sign(),x
  return B(S*S//x.h,up(S*S,x.l))
 def __truediv__(x,y):
  if type(y)==int and y>0:return B(x.l//y,up(x.h,y))
  return x*box(y).inv()
 def __rtruediv__(x,y):return x.inv()*y
 def sq(x):
  return B(min(x.l*x.l,x.h*x.h)>>320 if x.sign() else 0,up(x.norm()**2,S))
 def root(x):
  assert x.l>=0,x
  return B(isqrt(x.l*S),isqrt(x.h*S)+1)
 def pos(x):
  return B(max(x.l,0),max(x.h,0))
 def join(x,y):return B(min(x.l,y.l),max(x.h,y.h))
 def mid(x):return (x.l+x.h)/(2*S)
def box(x,h=None):
 if type(x)==B:return x
 return B(scaled(x),-scaled(-(x if h is None else h)))
O=box(1);Z=box(0)
def fuzz(x):return B(-x,x)
def dot(x,y):return sum((u*v for u,v in zip(x,y,strict=True)),Z)
def mv(A,x):return [dot(r,x) for r in A]
def trans(A):return list(zip(*A))
def mul(A,B):return [mv(trans(B),x) for x in A]
def times(x,t):return [v*t for v in x]
def add(x,y):return [a+b for a,b in zip(x,y,strict=True)]
R=[1,-1,-1,1];J=[1,1,-1,-1]
def rev(x):return [a*b for a,b in zip(R,x)]
def omega(x,y):return x[0]*y[2]+x[1]*y[3]-x[2]*y[0]-x[3]*y[1]
def adj(F):return [[F[j^2][i^2]*(J[i]*J[j]) for j in range(4)] for i in range(4)]
def back(F):return [[a*(-R[i]*R[j]) for j,a in enumerate(r)] for i,r in enumerate(adj(F))]
def hor(c,x):
 z=c[-1]
 for a in c[-2::-1]:z=z*x+a
 return z
def deriv(c):return [v*i for i,v in enumerate(c) if i]
def conv(x,y):
 p=[Z]*(len(x)+len(y)-1)
 for i,a in enumerate(x):
  for j,b in enumerate(y):p[i+j]+=a*b
 return p
@lru_cache(None)
def weights():
 t=nodes(n);assert len(set(t))==n and all(abs(a)<1 for a in t)
 for u,v in zip(t,t[::-1]):
  assert abs(u*v)+6*abs(u+v)<=1
 m=4096
 a=[int(v*2**50) for v in t]
 assert t==[Q(v,2**50) for v in a]
 b=max(prod(max(abs((j<<38)-v),abs(((j+1)<<38)-v)) for v in a) for j in range(-m,m))
 assert b<=64*2**(49*n)
 P=[O]
 for v in t:P=conv(P,[box(-v),O])
 W=[]
 for v in t:
  k=[O]
  for y in P[-2:0:-1]:k.append(k[-1]*box(v)+y)
  W.append(times(k[::-1],box(1/prod(v-u for u in t if u!=v))))
 return trans(W)
indices=list(cwr(range(4),4))
def even(i):return prod(R[k] for k in i)==1
@lru_cache(None)
def table(i):
 d=[]
 with open(f'data/{i}.txt') as f:
  for t in args(i):
   s=f.readline();assert s.startswith(t+' ')
   v=list(map(int,s.split()[5:]))
   assert len(v)==102
   d.append([B(m-r,m+r) for m,r in zip(v[::2],v[1::2])])
  assert f.read()==''
 if i==5:d=[shear(v) for v in d]
 coeff=[[dot(row,col) for row in weights()] for col in trans(d)]
 # epsilon contour radius 6 scaled units, entry bounds below
 M=10**(13 if i==0 else 33)
 # uniform errors on real [-1,1], also derivative by contour quotient
 err=box(Q(M*64,2**n*35**(n//2))*2).h
 if i==0:
  # error on |x|<=3/2, Cauchy Taylor coefficients; last coefficient folds tail.
  r=Q(3,2)
  eta=Q(2*M)*(Q(13,4)/35)**(n//2)
  for c in coeff:
   for j in range(n):c[j]+=fuzz(box(eta/r**j).h)
   c.append(fuzz(box(6*eta/r**n).h))
  # no folded products in getting low terms of M, use value directly
  err=0
 return coeff,err
def mat(x):return [x[i:i+4] for i in range(0,16,4)]
def trim(c,k):
 assert all(x.sign()==0 for x in c[:k])
 return c[k:]
@lru_cache(None)
def low():
 # M03,M30 and half-difference of diagonal entries vanish to order >=3
 A=mat(table(0)[0])
 def element(i,j):
  return [sum(u,Z) for u in zip(*(conv(times(A[k^2][i^2],-R[i]*R[k]*J[i]*J[k]),A[k][j]) for k in range(4)))]
 a,b,c,d=element(0,0),element(0,3),element(3,0),element(3,3)
 g=[(x-y)/2 for x,y in zip(a,d)]
 return [trim(u,3) for u in (g,b,c)]
def evaluate(i,x):
 coeff,err=table(i)
 mid=box(sum(slabs[i])/2);half=box((slabs[i][1]-slabs[i][0])/2)
 e=mid+half*x
 # F derivative and monodromy
 f=[hor(c,x)+fuzz(err) for c in coeff[:16]]
 F=mat(f)
 Fp=mat([(hor(deriv(c),x)+fuzz(err*(n*n+1)))/half for c in coeff[:16]])
 M=mul(back(F),F);Mp=mat(add(sum(mul(back(Fp),F),[]),sum(mul(back(F),Fp),[])))
 W=[hor(c,x)+fuzz(err) for c in coeff[16:]]
 return e,F,M,Mp,W

@lru_cache(None)
def basis_shift():
 # Replace coordinates 2,3 by 2-1,3-0 in each monomial
 cols=[]
 for idx in indices:
  seq=[((),1)]
  for j in idx:
   seq=[(t+(i,),m*b) for t,m in seq for i,b in ([(j,1)] if j<2 else [(j,1),(3-j,-1)])]
  cols.append([sum(m for t,m in seq if tuple(sorted(t))==a) for a in indices])
 return trans(cols)
def shear(w):
 F=mat(w)
 return sum(([a-d,b-c,c,d] for a,b,c,d in F),[])+mv(basis_shift(),w[16:])
