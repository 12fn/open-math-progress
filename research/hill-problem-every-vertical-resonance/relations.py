from band import *
from itertools import permutations
@lru_cache(None)
def perms(i):return list(set(permutations(i)))
def T(W,x,y,z,w):
 a=Z
 for c,idx in zip(W,indices):
  if c.norm():
   ps=perms(idx)
   a+=c*sum((x[i]*y[j]*z[k]*w[l] for i,j,k,l in ps),Z)/len(ps)
 return a
def T3(v):return v*(4*v.sq()-3)
def torus(modes,idx):
 v=modes[idx][0]
 a,b=O,v
 # no cyclic alias for driver harmonics to degree 12
 for _ in range(12):
  assert (b-1).sign()
  a,b=b,2*v*b-a
def both(data,modes):
 W=data[-1]; A,B,C=abc(W,modes)
 x,y=frame(modes[0]);z,w=frame(modes[1])
 corr=(T(W,x,x,z,z)+T(W,y,y,w,w)-T(W,x,x,w,w)-T(W,y,y,z,z)-4*T(W,x,y,z,w))*3/2
 d,f=[m[-1] for m in modes]
 for H in (B+corr,B-corr):
  assert (4*A*C-H.sq()).sign() or (2*A*f-H*d).sign() or (2*C*d-H*f).sign()
def cubic(data,modes):
 W=data[-1]
 A,B,C=abc(W,modes)
 x,y=frame(modes[0]);z,w=frame(modes[1])
 v=modes[0][0]
 h=(4*v.sq()-1).sign()
 assert h
 # h must be the direction in which the matrix M itself turns the two modes
 M=data[2]
 s=omega(x,mv(M,x))/omega(x,y);r=omega(z,mv(M,z))/omega(z,w)
 assert (s*(3-4*s.sq())).sign()*r.sign()==h
 E=T(W,x,x,x,z)-3*T(W,x,y,y,z)+h*(3*T(W,x,x,y,w)-T(W,y,y,y,w))
 d,f=[m[-1] for m in modes]
 return [-d*E,4*f*A-2*d*B,3*f*E,2*f*B-4*d*C],E,h
def geom(data,modes,k,h):
 e,F,M,Mp,W=data
 x,y=frame(modes[0]);z,w=frame(modes[1])
 # P1 at zero, P3 at pi/2
 u=add(x,times(z,k));v=add(y,times(w,-h*k))
 assert u[0].sign() and v[1].sign()
 shift=int(e.l>S)
 assert (u[3]-(2*e+shift)*u[0]).sign() and (v[2]+(2*e-shift)*v[1]).sign()
 # C at t = -theta/2 + s. First axis at s=0, second at pi/2
 def tilt(l,r,m):
  a=((1+m)/2).root();b=((1-m)/2).root()
  return mv(F,add(times(l,a),times(r,-b))),mv(F,add(times(l,b),times(r,a)))
 p,q=tilt(x,y,modes[0][0])
 # relative sign (-1)^j for 3theta=h theta2+2pi j
 sg=(2*modes[0][0]-1).sign()
 assert sg
 a,b=tilt(z,w,modes[1][0])
 assert not p[0].sign() and not q[1].sign() and not a[0].sign() and not b[1].sign()
 P,Q0,U,V=p[1],q[0],a[1]*sg*k,b[0]*sg*k*h
 # C components (P + U*(4 cos^2 - 3)) cos , (Q + V*(4 cos^2 - 1)) sin
 assert (P+U).sign() and (Q0-V).sign()
 assert (p[2]+a[2]*sg*k).sign() and (q[3]-b[3]*sg*k*h).sign()
 assert (P*V-Q0*U-2*U*V).sign() or (P+U*box(-3,1)).sign() or (Q0+V*box(-1,3)).sign()
def valid(i,x,idx):
 data,modes=el(i,x)
 if idx==2:
  torus(modes,0)
  both(data,modes)
  return True
 modes=[modes[idx],modes[1-idx]]
 torus(modes,0)
 c,E,h=cubic(data,modes)
 # find rational brackets and prove sign change
 vals=[Q(j,64) for j in range(-128,129)]+[Q(j) for j in range(-100,101)]
 vals=sorted(set(vals))
 for t0,t1 in zip(vals,vals[1:]):
  u,v=box(t0),box(t1)
  if hor(c,u).sign()*hor(c,v).sign()!=-1:continue
  for _ in range(12):
   mid=B((u.l+v.l)//2,(u.l+v.l)//2)
   if hor(c,mid).sign()==0:break
   if hor(c,u).sign()==hor(c,mid).sign():u=mid
   else:v=mid
  k=u.join(v)
  if not hor(deriv(c),k).sign():continue
  try:geom(data,modes,k,h)
  except AssertionError:continue
  assert hor(c,u).sign()*hor(c,v).sign()==-1
  return k
 return False
