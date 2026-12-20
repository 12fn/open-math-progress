from math import *
p=tan(pi/10);r=tan(pi/5);H=.5/tan(pi/5)+.5/sin(pi/5);M=(H+r/2)/(1+r/2)
def f(x,y,z):
 c=1/hypot(z,1);return (abs(x-y*z)+abs(y+x*z))*c/2
def A(t,d,z):
 return f(t,1,z)+(1-p*d)*f(0,1,z)+(d+t)/2*f(-1,-p,z)+(d-t)/2*f(1,-p,z)
def B(t,z):
 return f(t,1,z)+(1+t/r)/2*f(r,1,z)+(1-t/r)/2*f(-r,1,z)
print(p,r,H,M)
for i in range(11):
 t=p*i/10;Z=[0,t,-p,p,r,-r]
 b=min(B(t,z) for z in Z)
 d=2*(b*M-H)
 print(round(t,4),round(b,5),Z.index(min(Z,key=lambda z:B(t,z))),round(d,4),[round(A(t,d,z)-b,5) for z in Z[:4]])
