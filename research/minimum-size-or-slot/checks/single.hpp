// Best single minimum size (fish at full phi above it), over food. Floating point.
#pragma once
#include "dual.hpp"
inline double singq(const Par&P,double r,double f,double&c,double F){ // yield per food of the single rule with R=B, fishing rate F
  double B=1/(r*f),d=f-P.xb,k=P.k,A=P.A>0?P.A:INFINITY; double am=P.m<=P.xb?0:log(d/(f-P.m))/k; double c3[4],c2[4];cub(f,d,1,0,c3);cub(f,d,0,1,c2);
  auto seg=[&](const double*g,double cc,double a,double b){return b<=a?0.:exp(-cc*a)*integ(g,k,cc,a,b);};
  auto R=[&](double c){ double s=0; if(c>am)s+=seg(c3,1,am,c); double l=max(c,am); if(l<A)s+=exp(F*c)*seg(c3,1+F,l,A); return s;};
  double top=isinf(A)?60:A; if(R(0)>B||R(top)<B)return NAN; double lo=0,hi=top; for(int i=0;i<70;i++){double z=.5*(lo+hi);if(R(z)<B)lo=z;else hi=z;} c=.5*(lo+hi);
  return F*exp(F*c)*seg(c3,1+F,c,A)/(seg(c2,1,0,c)+exp(F*c)*seg(c2,1+F,c,A));}
inline double bestsingle(const Par&P,double r,double h,double F,double&fb,double&cb,int N=1500){double Y=0,f1=1/(1+h); for(int pass=0;pass<3;pass++){double a=pass?fb-(f1-P.m)/pow(N,pass):P.m+1e-9,b=pass?min(f1,fb+(f1-P.m)/pow(N,pass)):f1; double f0=fb; for(int i=1;i<N;i++){double f=a+(b-a)*i/N,c;double q=singq(P,r,f,c,F);if(isnan(q))continue;double y=q*(1-h*f/(1-f))/f;if(y>Y){Y=y;f0=f;cb=c;}} fb=f0;} return Y;}
