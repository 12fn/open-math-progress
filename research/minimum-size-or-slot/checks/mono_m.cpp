// xb=0,f=1,A=inf: sign changes in m of the explicit criterion. usage: mono_m N seed mode ; mode 0: r fixed; 1: lifetime output rho fixed
// A pattern is read for m growing: S = the single size passes the condition, x = it fails. Exit code 1 if in mode 1 an x is ever followed by an S.
#include "dual.hpp"
#include <cstdio>
#include <cstdlib>
#include <random>
#include <map>
double crit(double k,double phi,double m,double B,double&ac,double&am){ double xb=0,c3[4],c2[4];cub(1,1,1,0,c3);cub(1,1,0,1,c2); am=-log1p(-m)/k;
  auto Rth=[&](double a){ if(a>=am)return exp(-am)*integ(c3,k,1,am,a)+exp(-a)*integ(c3,k,1+phi,a,INFINITY); return exp(-a-(1+phi)*(am-a))*integ(c3,k,1+phi,am,INFINITY);};
  if(Rth(0)>=B)return NAN; double hi=am+1;while(Rth(hi)<B){hi=am+2*(hi-am);if(hi>600)return NAN;} double lo=0; for(int i=0;i<200&&hi-lo>1e-15*hi;i++){double z=.5*(lo+hi);if(Rth(z)<B)lo=z;else hi=z;} ac=.5*(lo+hi);
  double Ep=exp(-ac)*integ(c2,k,1+phi,ac,INFINITY),Cp=exp(-ac)*integ(c3,k,1+phi,ac,INFINITY),E=integ(c2,k,1,0,ac)+Ep,q=phi*Cp/E,xs=(3*k-q)/(1+3*k),Xh=Cp/Ep;
  if(ac>=am){double ax=xs<m?(xs<=xb?0.:-log1p(-xs)/k):am; return (xs*(exp(-am)*integ(c2,k,1,am,ac)+Ep-B/Xh)-exp(-ax)*(integ(c3,k,1,ax,am)-xs*integ(c2,k,1,ax,am)))/E;}
  return exp(-ac)*(xs*integ(c2,k,1+phi,ac,am)-integ(c3,k,1+phi,ac,am))/E;}
int main(int c,char**v){if(c!=4){fputs("usage: mono_m N seed mode\n",stderr);return 64;}int back=0,none=0;int N=atoi(v[1]);mt19937_64 g(atoi(v[2]));int mode=atoi(v[3]);uniform_real_distribution<double>U(0,1);auto L=[&](double a,double b){return a*pow(b/a,U(g));};
 map<string,int>C;map<string,int>ex;
 for(int t=0;t<N;t++){double k=L(.05,20),phi=L(.02,500),c3[4];cub(1,1,1,0,c3); double B0=integ(c3,k,1,0,INFINITY)*L(1e-6,1),R=1/L(1e-4,1); string s;char last=0;double ms[8];int nm=0;
  for(int i=1;i<400;i++){double m=i/400.,am=-log1p(-m)/k,ac; double BM=exp(-am)*integ(c3,k,1,am,INFINITY);double B=mode?BM/R:B0; if(B>=BM*.99999)break; double w=crit(k,phi,m,B,ac,am); if(isnan(w)||fabs(w)<1e-11)continue; char ch=w>=0?'S':'x'; if(ch!=last){s+=ch;last=ch;if(nm<8)ms[nm++]=m;}}
  C[s]++; if(s.empty())none++; if(s.find("xS")!=string::npos)back++; if(s.size()>2&&ex[s]++<4){printf("%s k=%g phi=%g B0=%g R=%g at",s.c_str(),k,phi,B0,R);for(int i=0;i<nm;i++)printf(" %.4f",ms[i]);puts("");}}
 for(auto&x:C)printf("%s:%d ",x.first.c_str(),x.second);printf("\ncases where the single size fails and holds again: %d ; cases with nothing to compare: %d\n",back,none);return (mode==1&&back>0)||none*2>N;}
