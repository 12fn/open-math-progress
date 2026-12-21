import numpy as np
for a,w in [(3,39),(2,19),(4,67),(5,103),(10,403)]:
 A=a*a+1
 r=(np.sqrt(w*w+4*w*a*a)-w)
 p,q=4*A,5*A
 def b(u):return np.sqrt(u-A)*(1+2*w/u)
 print(a,w,'r,p,q',r,p,q,'b',b(r),b(p),b(q),'off limit',np.sqrt(w*w/4-a**2))
 def roots(u):
  D0=u*u-4*a*a*(u-A)
  return np.roots([1,4*w*(w-1),8*w*u*u-4*w*w*(u*u+2*u+D0),16*w*w*u**3])
 seq=[]
 for u in np.geomspace(A,q*10,5000):
  R=roots(u); v=sum(1 for d in R if d.imag==0 and u*u-4*a*a*(u-A)<d.real<u*u)
  if not seq or seq[-1][1]!=v:seq.append((round(float(u),3),v))
 print(seq)
