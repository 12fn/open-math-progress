// Theorem T by stepping the model in original units (written separately). Smallest share of the better path after many periods,
// for a survival K halfway between the threshold K0 and 1, and for K 3 percent below K0.
#include <cstdio>
#include <cmath>
#include <cstdlib>
#include <initializer_list>
typedef long double D;
D run(D dl,D B,D K,D ratio,long T,D odd){D p=1,P=ratio,Q=ratio,Fx=0,Bx=0,mn=1;for(long t=0;t<T;t++){D f=1,b=t%2?odd:2*B;D a=f/(p+P),c=b/(p+Q);D yp=a*p,yP=a*P,zp=c*p,zQ=c*Q;D yQ=Fx,zP=Bx;Fx=K*yP;Bx=K*zQ;
  if(t>=T-2000){D s=p/(p+P),q=p/(p+Q);if(s<mn)mn=s;if(q<mn)mn=q;}p=dl*(p+yp+zp);P=dl*(P+yP+zP);Q=dl*(Q+yQ+zQ);}return mn;}
int main(){int bad=0;for(D e:{.05L,.3L,.5L,.9L,.99L})for(D B:{.5L,5.L}){D K0=sqrtl((2*B*(1-e)+2-e)/(2*B*(1-e+e*e)+2-e));D hi=K0+(1-K0)*.5L,lo=K0*.97L;long T=e<.1?20000000:2000000;
   D x=run(1-e,B,hi,1e-6L,T,0),y=run(1-e,B,lo,1e-6L,T,0),z=run(1-e,B,hi,1e-6L,T,1e-3L*B);printf("eps %.2Lf B %.1Lf K0 %.6Lf  K=(1+K0)/2: smallest share of the better path at the end %.3Le (odd inflow .001B: %.3Le)   K=.97K0: %.6Lf\n",e,B,K0,x,z,y);
   if(!(x<.9L&&z<.9L&&y>.999L))bad++;}
 if(bad){printf("FAILED %d\n",bad);return 1;}puts("ALL OK");}
