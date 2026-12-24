// d log Y / d log f at xb=0: formula  -f h/((1-f)(1-f-hf)) + p[4B^+S_m mu^4/(k(1-mu))]/(q^E^)  against central differences.
// Exit by assertion if one of the 12 cases disagrees by more than 1e-4 or gives nan.
#include "dual.hpp"
#include <cstdio>
#include <cassert>
#ifdef NDEBUG
#error assertions required
#endif
int main(){ int n=0; double T[4][5]={{1,5,.6,100,.05},{.83333,5,.266,108.858,.25},{2,3,.5,60,.2},{.4,8,.6,3000,.1}}; for(auto&t:T)for(double u:{.45,.7,.9}){Par P{t[0],t[1],t[2],0,0};double r=t[3],h=t[4],f1=1/(1+h),lo=t[2],hi=f1;for(int i=0;i<80;i++){double c=.5*(lo+hi);if(rho(P,r,c)>1)hi=c;else lo=c;}double f=hi+(f1-hi)*u,p,q,e=1e-5;Sol S;
  double a=yieldf(P,r,h,f*(1+e),p,q,S),b=yieldf(P,r,h,f*(1-e),p,q,S);double Y=yieldf(P,r,h,f,p,q,S); if(isnan(a)||isnan(b)||isnan(Y)||Y<=0)continue; double num=log(a/b)/(2*e);
  double mu=t[2]/f,am=-log(1-mu)/t[0],Sm=1,pr=0; for(size_t i=0;i<S.u.size();i++){double nx=i<S.sw.size()?S.sw[i]:1e9; double d=min(nx,am)-pr; if(d>0)Sm*=exp(-(1+S.u[i]*t[1])*d); pr=nx;}
  double Bh=1/(r*pow(f,4)),E=S.E/f/f,Q=q/f, th=-f*h/((1-f)*(1-f-h*f))+p*(4*Bh+Sm*pow(mu,4)/(t[0]*(1-mu)))/(Q*E); printf("f=%.4f %s formula %.7f numeric %.7f\n",f,pat(S).c_str(),th,num); assert(fabs(th-num)<1e-4*(1+fabs(num)));n++;}
 assert(n==12); puts("12 cases: formula and difference quotient agree");}
