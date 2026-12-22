"""Additional interval consistency tests. No reliance on floating point."""
from events import *

def overlap(a,b):return a.l<=b.h and b.l<=a.h
def edges():
 for i in range(4):
  u=evaluate(i,O);v=evaluate(i+1,-O)
  for j in range(5):
   a,b=u[j],v[j]
   if j==0:a,b=[a],[b]
   elif j<4:a,b=sum(a,[]),sum(b,[])
   assert all(overlap(x,y) for x,y in zip(a,b,strict=True))
 print("Adjacent F, M, derivative, quartic enclosures agree")
def quart(W,x):
 return sum((a*prod(x[j] for j in ids) for ids,a in zip(indices,W)),Z)
def point(m,c,s):
 x,y=frame(m)
 return add(times(x,c),times(y,s))
def moments(i):
 x=box(Q(2,5))
 U=evaluate(i,x)[4]
 data,modes=el(i,x)
 A,B0,C=abc(data[-1],modes)
 a=box(Q(7,9));b=box(Q(-2,5))
 def root(c):return ((O+c)/2).root()
 c=root(root(Z));s=root(-root(Z))
 phase=[]
 p,q=O,Z
 for _ in range(16):
  phase.append((p,q))
  p,q=p*c-q*s,p*s+q*c
 assert overlap(p,O) and overlap(q,Z)
 f=[times(point(modes[0],p,q),a) for p,q in phase]
 g=[times(point(modes[1],p,q),b) for p,q in phase]
 indep=A*a.sq().sq()+B0*a.sq()*b.sq()+C*b.sq().sq()
 avg=sum(quart(U,add(r,t)) for r in f[::2] for t in g[::2])/32
 assert overlap(avg,indep)
 _,E,h=cubic(data,modes)
 avg=sum(quart(U,add(f[j],g[(3*h*j)%16])) for j in range(16))/8
 assert overlap(avg,indep+E*a.sq()*a*b)
 X,Y=frame(modes[0]);Z1,W=frame(modes[1])
 H=data[-1]
 corr=(T(H,X,X,Z1,Z1)+T(H,Y,Y,W,W)-T(H,X,X,W,W)-T(H,Y,Y,Z1,Z1)-4*T(H,X,Y,Z1,W))*3/2
 for off,sgn in [(0,1),(-4,-1)]:
  avg=sum(quart(U,add(f[j],g[(off-j+shift)%16])) for j in range(16) for shift in (0,8))/16
  assert overlap(avg,indep+sgn*corr*a.sq()*b.sq())
 print('Direct circle moments agree on slab',i)
def velocity():
 # At event 2, use a discrete Fourier projection and linear equations
 # in the original 4-vector, including the first harmonic solvability test.
 x=near(3,66044938)
 e,F,M,Mp,U=evaluate(3,x)
 data,modes=el(3,x)
 v,k,t,b,c,sg,d=modes[0];w=modes[1][0]
 P=[O,Z,Z,k]
 si=(1-v.sq()).root()
 N=times(add(mv(M,P),times(P,-v)),1/si)
 def cubicpart(y):
  # compose the cubic half-map and its inverse by reversal directly
  def kick(r):
   x=grad(U,r)
   return [x[2],x[3],-x[0],-x[1]]
  z=mv(M,kick(y))
  r=mv(adj(F),rev(mv(F,y)))
  return add(z,rev(kick(r)))
 t=((O+Z)/2).root()
 circles=[(O,Z),(t,t),(Z,O),(-t,t),(-O,Z),(-t,-t),(Z,-O),(t,-t)]
 vectors=[add(times(P,p),times(N,q)) for p,q in circles]
 terms=[cubicpart(y) for y in vectors]
 alpha=-sum(omega(mv(M,y),c) for y,c in zip(vectors,terms))/sum(omega(mv(M,y),mv(Mp,y)) for y in vectors)
 assert -874*S<alpha.l*1000 and alpha.h*1000<-873*S
 res=[add(c,times(mv(Mp,y),alpha)) for y,c in zip(vectors,terms)]
 def row(z):return z[3]-k*z[0]
 ans=Z
 for j,co,ss in [(1,v,si),(3,4*v*v*v-3*v,3*si-4*si*si*si)]:
  for l,z in enumerate(res):
   p,q=circles[j*l%8]
   ans+=(row(mv(adj(M),z))*(p*co-q*ss)-row(z)*p)/(8*(w-co))
 assert 2811*S<ans.l*1000 and ans.h*1000<2815*S
 print('Eight-angle velocity check',alpha.short(),ans.short())
if __name__=='__main__':
 edges()
 for i in (2,3,5):moments(i)
 velocity()
