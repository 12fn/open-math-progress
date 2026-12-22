from relations import *
def near(i,a):
 h=box(Q(a,10**8),Q(a+1,10**8));x=scaled_x(i,ep(h))
 assert x.norm()<S
 return x
def grad(W,x):
 y=[Z]*4
 for c,idx in zip(W,indices):
  for j,m in enumerate(idx):y[m]+=c*prod(x[k] for k in idx[:j]+idx[j+1:])
 return y
def vel():
 x=near(3,66044938)
 e,F,M,Mp,W=evaluate(3,x)
 data,modes=el(3,x)
 A,B,C=abc(data[-1],modes)
 v,k,t,b,c,sg,d=modes[0];w=modes[1][0]
 assert v.sign() and w.sign() and (v+w).sign() and (T3(w)-v).sign()
 assert (2*A*modes[1][-1]-B*d).sign()
 # no multiple of the selected angle up through 5 equals +/- companion
 a,r=O,v
 for j in range(1,6):
  assert (r-w).sign()
  a,r=r,2*v*r-a
 # q>12
 torus(modes,0)
 assert not (k-2*e).sign()
 k=2*e
 s=(1-v.sq()).root()
 X=[O,Z,Z,k];Y=[Z,b*sg/s,b*sg*t/s,Z]
 alpha=4*A/(d*c)
 RM=[times(l,j) for l,j in zip(M,R)]
 def force(x,norm2=1):
  u=add(grad(W,x),mv(trans(RM),grad(W,mv(RM,x))))
  return add(times(mv(Mp,x),alpha*norm2),mv(M,[u[2],u[3],-u[0],-u[1]]))
 g=force(X);h=force(Y)
 plus,minus=force(add(X,Y),2),force(add(X,times(Y,-1)),2)
 u=add(times(add(plus,minus),box(Q(1,2))),times(g,-1)) # cos sin^2
 z=add(times(add(plus,times(minus,-1)),box(Q(1,2))),times(h,-1))
 total=Z
 for co,si,fc,fs in [(v,s,add(times(g,3),u),add(z,times(h,3))),
                      (T3(v),s*(4*v.sq()-1),add(g,times(u,-1)),add(z,times(h,-1)))]:
  vec=add(mv(adj(M),add(times(fc,co),times(fs,-si))),times(fc,-1))
  total+=(vec[3]-k*vec[0])/(8*(w-co))
 D=-(k.sq()+1+2*e.sq()-12*e.sq()-4*e*k)/(1+2*e.sq())
 value=total+k-2*e*(1+D)-2*alpha
 print('event 2 alpha correction velocity',alpha.short(),total.short(),value.short())
 assert value.sign()
def fold():
 x=near(3,58672266)
 data,modes=el(3,x)
 A,B,C=abc(data[-1],modes)
 v,w=[m[0] for m in modes]
 assert (T3(v)-w).sign() and (T3(w)-v).sign() and v.sign() and w.sign() and (v+w).sign()
 p,q=frame(modes[1]);om=omega(p,q)
 assert om.sign()==-1 and C.sign()==1
 print('event 1 omega C',om.short(),C.short())
if __name__=='__main__':fold();vel()

def specials():
 for j,i,a in [(1,3,58672266),(4,4,76070116),(18,5,130802935)]:
  x=near(i,a)
  data,modes=el(i,x)
  v,w,A,B,C,H,s,t,d,f=test(i,x)
  print('special',j,'s1 s2',s.short(),t.short())
  if j==1:assert s.sign()
  else:
   assert not (v+1).sign() and t.sign() and w.sign() and (T3(w)-v).sign() and (T3(v)-w).sign()
if __name__=='__main__':specials()
