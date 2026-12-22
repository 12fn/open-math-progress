from pieces import *
def ep(h):
 h=box(h)
 return (h*h*h/2).root()
def scaled_x(i,e):
 a,b=map(box,slabs[i])
 return (2*e-a-b)/(b-a)
def certify():
 # use rational endpoints of the given height interval
 i=2;x=scaled_x(i,ep(box(Q(4145,10000),Q(4355,10000))))
 assert x.norm()<S
 N=128
 rows=[]
 for j in range(N):
  y=B(x.l+j*(x.h-x.l)//N,x.l+(j+1)*(x.h-x.l)//N)
  r=test(i,y)
  rows.append(r)
 out=[]
 for col in trans(rows):
  z=B(min(a.l for a in col),max(a.h for a in col))
  out.append(z)
 print('band * 1000 lower/upper',*[z.short(3) for z in out])
 v,w,A,B1,C,H,s,t,d,f=out
 assert s.sign()==-1 and t.sign()==1 and d.sign()==1 and f.sign()==-1
 # test all relations via Chebyshev cosines
 def T(k,v):
  p=O;q=v
  for _ in range(abs(k)):p,q=q,2*v*q-p
  return p
 for j in range(5):
  for k in range(5-j):
   if j+k:assert (T(j,v)-T(k,w)).sign(),(j,k)
 print('no relations through weight 4 on entire band')
if __name__=='__main__':certify()
