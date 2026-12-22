from explore import *
def params(a,b):
 # e,f deficits largest on left. theta11 and theta1r decrease
 e,f=-emp(1,1,a),-emp(1,a,a)
 m=(e+2*f)/(ang(b,1,1)+4*ang(b,1,b)-2*pi)
 D=2*ang(b,1,1)+2*ang(b,1,b)+pi/3-2*pi
 n=(2*e+f)/D
 t=2*ang(a,1,1)+2*ang(a,1,a)+pi/3-2*pi
 K=t/(2*a*(2*cos(pi/3-t)-1))
 z=.027 if b<.47 else .035 if b<=.482 else .043 if b<=.489 else .047
 p=(e+f)/(2*pi-ang(a,1,1)-2*ang(a,1,a)-2*pi/3)
 return [ceil(10000*x)+1 for x in (p,m,n,K)]+[round(10000*z),ceil((n+.0002-z)*(K+.0002)*10000)+1,ceil((2*e+f)*10000)+1]
if __name__=='__main__':
 a=4532
 for b in [4570,4610,4650,4690,4730,4770,4810,4850,4880,4900,4917]:
  print(a,b,*params(a/1e4,b/1e4))
  a=b
