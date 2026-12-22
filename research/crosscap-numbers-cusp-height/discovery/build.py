from color import *
from decimal import Decimal as D,getcontext
getcontext().prec=100
class P:
 def __init__(self,x,y=None):
  if y is None:x,y=x.real,x.imag
  self.x,self.y=D(x),D(y)
 def __mul__(a,b):return P(a.x*b.x-a.y*b.y,a.x*b.y+a.y*b.x)
 def __add__(a,b):return P(a.x+b.x,a.y+b.y)
 def __sub__(a,b):return P(a.x-b.x,a.y-b.y)
 def rec(a):
  r=a.x*a.x+a.y*a.y
  return P(a.x/r,-a.y/r)
 def dump(a):return [int(u*10**80) for u in (a.x,a.y)]
def improve(g,Z,l):
 n=len(g);E=setup(g)[0][:-1]+[l[0]]
 A=[[e[3*i]/z+e[3*i+1]/(1-z)-e[3*i+2]/(z*(1-z)) for i,z in enumerate(Z)] for e in E]
 B=[[P(x) for x in row] for row in inv(A)]
 one=P(1)
 Z=[P(z) for z in Z]
 for _ in range(8):
  S=[u for z in Z for u in (z,(one-z).rec(),one-z.rec())]
  F=[]
  for e,t in zip(E,[1]*(n-1)+[l[1]]):
   b=P(t)
   for a,x in zip(e,S):
    for j in range(abs(a)):b=b*(x if a>0 else x.rec())
   F.append(b-one)
  Z=[z-sum((x*y for x,y in zip(row,F)),P(0)) for z,row in zip(Z,B)]
 print(max(abs(z.y) for z in F))
 return [z.dump() for z in Z]
for k,(pd,s) in enumerate(zip(pds,ss)):
 g=decode(s);Z,l=solve(g);T,L=develop(g,Z)
 m=L[0];lam=next(t for t in L if abs((t[1]/m[1]).imag)>0.01)
 assert m[2:]==l[2:]
 print(m,lam)
 seed,charts,sign0=[([0,2,6],[[0,0,3,-1],[2,0,2,0]],-1),([5,0,1],[[4,0,3,0],[0,1,3,0]],1)][k]
 print(complete(rel(pd),seed))
 cert=dict(pd=pd,mask=[0,799][k],faces=g,centers=improve(g,Z,l),m=m[2:],l=lam[2:],height=[1469,1360][k],seed=seed,charts=charts,sign=sign0)
 json.dump(cert,open(['11n_179.json','12n_669.json'][k],'w'),indent=1)
