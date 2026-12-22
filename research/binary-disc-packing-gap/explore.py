from math import *
from itertools import product
d=pi/sqrt(12)
def A(a,b,c):return acos((b*b+c*c-a*a)/(2*b*c))
def E(a,b,c,x,y,z):
 return d*sqrt((a+b+c)*(b+c-a)*(a-b+c)*(a+b-c))/4-(x*x*A(a,b,c)+y*y*A(b,c,a)+z*z*A(c,a,b))/2
def ang(x,y,z):return A(y+z,x+z,x+y)
def emp(x,y,z):return E(y+z,x+z,x+y,x,y,z)
def test(r):
 e,f=emp(1,1,r),emp(1,r,r)
 print(r,e,f)
 for q in [1,r]:
  th=[ang(q,x,y) for x,y in [(1,1),(1,r),(r,r)]]
  print(th)
  for i,j,k in product(range(11),range(0,11,2),range(11)):
   if i*k and not j:continue
   a=2*pi-sum(x*y for x,y in zip(th,[i,j,k]))
   if abs(a)<.28:print(i,j,k,round(a,6))
 for x,y,z in product([1,r],repeat=3):
  if y<z:continue
  a,b,c=y+z,x+z,x+y
  v,w=(a*a+b*b-c*c)/a,(a*a+c*c-b*b)/a
  de=(v*y*y+w*z*z+a*((b*b+c*c-a*a)*d-2*x*x))/2
  print(''.join('1' if t==1 else 'r' for t in (x,y,z)), de, [sum(i for i,j in [(2*a,x),(abs(v),y),(abs(w),z)] if j==q) for q in [1,r]])
  h=sqrt(y*(y+2*x))+sqrt(z*(z+2*x))
  print('stretch',h,E(h,b,c,x,y,z))
if __name__=='__main__':
 for r in [.4533,.46,.48,.4917]:test(r)

# Exploratory stress test of the same slopes outside the proved interval.
if __name__=='__main__':
 for r in [.4445,.5145]:
  e,f=-emp(1,1,r),-emp(1,r,r)
  print('outer test',r,'400',4*e/(2*pi-4*ang(r,1,1)),
        '140',(e+2*f)/(ang(r,1,1)+4*ang(r,1,r)-2*pi))
