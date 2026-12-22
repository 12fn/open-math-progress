// Direct event simulation from the text of section 3.1 (no balance equations), Table 7 parameters Ke/Ko=3, 1/nu=1, mu/nu=.5.
// usage: sim s1 S1 s2 S2 EVENTS SEED
#include <cstdio>
#include <cstdlib>
#include <random>
#include <cmath>
int main(int,char**v){int s=atoi(v[1]),S=atoi(v[2]),t=atoi(v[3]),T=atoi(v[4]);double n=atof(v[5]);std::mt19937_64 r(atoi(v[6]));
 const double lam=5,mu=.5,nu=1,h=1,b=100,Ko=10,Ke=30,co=5,ce=5; std::exponential_distribution<double>E(1);
 int x=S;bool on=true;double c=0,tm=0,td=E(r)/lam,ts=E(r)/mu,sc=0,sq=0;int B=100;double tl=0;
 for(int k=0;k<B;k++){double c0=c,t0=tm;for(double e=0;e<n/B;e++){double u=std::fmin(td,ts);c+=h*x*(u-tm);tm=u;
   if(td<ts){td=tm+E(r)/lam; if(x>0)x--; else c+=b;} else {on=!on;ts=tm+E(r)/(on?mu:nu); if(!on&&x<=t&&T>x){c+=Ke+ce*(T-x);x=T;}}
   if(on&&x<=s){c+=Ko+co*(S-x);x=S;}} double m=(c-c0)/(tm-t0);sc+=m;sq+=m*m;}
 double m=sc/B;printf("(%d,%d,%d,%d) %.5f +- %.5f\n",s,S,t,T,m,std::sqrt((sq/B-m*m)/(B-1)));}
