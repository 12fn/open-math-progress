from enclose import *
def el(i,x):
 e,F,M,Mp,W=evaluate(i,x)
 m=(M[0][0]+M[3][3])/2
 g=(M[0][0]-M[3][3])/2; a=M[0][3];b=M[3][0]
 gp=(Mp[0][0]-Mp[3][3])/2; ap=Mp[0][3];bp=Mp[3][0];mp=(Mp[0][0]+Mp[3][3])/2
 if i==0:
  g,a,b=[hor(c,x) for c in low()]
  W=[hor(trim(c,2),x)*256 if even(idx) else Z for c,idx in zip(table(0)[0][16:],indices)]
 else:
  W=[v if even(idx) else Z for v,idx in zip(W,indices)]
 delta=(g.sq()+a*b).pos().root()
 ks=[(sg*delta-g)/a for sg in (-1,1)]
 if i==0:
  delta=delta*x*x*x
  M1=mat([hor(trim(c,1),x)*16 for c in stripM()])
 else:M1=M
 modes=[]
 for j,sg in enumerate([-1,1]):
  v=m+delta*sg
  k,t=ks[j],ks[1-j]
  # b,c for M on plus and minus lines; divided by epsilon on slab 0
  Bm=M1[1][0]+M1[1][3]*k; Cm=M1[0][1]+M1[0][2]*t
  sign=(Bm-Cm).sign()
  # weight = sign(b) (lambda - lambda') * derivative / M03
  d=sign*((mp*sg*delta+g*gp)*2+ap*b+a*bp)/a if i else Z
  modes.append((v,k,t,Bm*sign,-Cm*sign,sign,d))
 return (e,F,M,Mp,W),modes
@lru_cache(None)
def stripM():
 A=mat(table(0)[0])
 return [[sum(u,Z) for u in zip(*(conv(times(A[k^2][i^2],-R[i]*R[k]*J[i]*J[k]),A[k][j]) for k in range(4)))] if R[i]!=R[j] else [Z,Z] for i in range(4) for j in range(4)]
def cov(mode):
 v,k,t,b,c,sg,d=mode
 return [[c,Z,Z,c*k],[Z,b,b*t,Z],[Z,b*t,b*t*t,Z],[c*k,Z,Z,c*k*k]]
def contract(W,A,B):
 s=Z
 for z,(i,j,k,l) in zip(W,indices):
  if not z.norm():continue
  s+=z*((A[i][j]*B[k][l]+A[i][k]*B[j][l]+A[i][l]*B[j][k])+(B[i][j]*A[k][l]+B[i][k]*A[j][l]+B[i][l]*A[j][k]))
 return s
def abc(W,modes):
 U,V=map(cov,modes)
 return contract(W,U,U)/8,contract(W,U,V)/2,contract(W,V,V)/8
def frame(mode):
 v,k,t,b,c,sg,d=mode
 u=c.root();w=b.root()*sg
 return [u,Z,Z,u*k],[Z,w,w*t,Z]
def checklow(i,x,mode):
 e=box(Q(1,16))*x
 # 4 v (1-v^2)/e^2 against distance/e^2
 g,a,b=[hor(c,x) for c in low()]
 delta=(g.sq()+a*b).root()
 for v,k,t,b,c,sg,d in mode:
  if (4*v*b*c-2*e*4096*delta).sign()!=1:return False
 return True
def test(i,x):
 data,modes=el(i,x)
 e,F,M,Mp,W=data
 v,w=modes[0][0],modes[1][0]
 assert all(m[5] for m in modes)
 A,B,C=abc(W,modes)
 d,f=[m[-1] for m in modes]
 s=2*A*f-B*d;t=2*C*d-B*f
 if i==0:assert checklow(i,x,modes)
 return v,w,A,B,C,4*A*C-B*B,s,t,d,f
if __name__=='__main__':
 import sys
 for i in map(int,sys.argv[1:]):
  for a in range(0 if i==0 else -10,11,2):
   x=box(Q(a,10))
   print(i,a,*['%.6g'%z.mid() for z in test(i,x)])
