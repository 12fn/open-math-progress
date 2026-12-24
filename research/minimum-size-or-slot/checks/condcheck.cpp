// Theorem 2 against the dual solver (dual.hpp). Fixed food level, A=infinity, f=1: compares pattern of dual optimum with the explicit criterion. usage: condcheck N seed most_mismatches_allowed
// Cases in which either side returns nan test nothing; they are counted and printed, never taken as agreement.
// Every mismatch is printed, and check_hp.py decides it at 60 digits. All those seen have the pattern 0: the switch age is so late that
// the solver, in double precision, no longer finds it. Exit code 1 if there are more mismatches than allowed, if one has another pattern,
// or if more than 3 percent of the cases are nan.
#include "dual.hpp"
#include <cstdio>
#include <cstdlib>
#include <random>
#include <map>
int main(int c,char**v){if(c!=4){fputs("usage: condcheck N seed most_mismatches_allowed\n",stderr);return 64;}int nan1=0,nan2=0,close_=0,other=0;int N=atoi(v[1]);mt19937_64 g(atoi(v[2]));uniform_real_distribution<double>U(0,1);auto L=[&](double a,double b){return a*pow(b/a,U(g));};
 map<string,int>C;int bad=0,n=0,hyp=0,suffbad=0,s1=0;
 while(n<N){double k=L(.1,10),phi=L(.05,200),m=.02+.93*U(g),xb=U(g)<.5?0.001:L(1e-4,.8); if(m<xb)continue; Par P{k,phi,m,xb,0};
  double am=log((1-xb)/(1-m))/k,c3[4],c2[4];cub(1,1-xb,1,0,c3);cub(1,1-xb,0,1,c2);
  double Bmax=exp(-am)*integ(c3,k,1,am,INFINITY),Bmin=exp(-(1+phi)*am)*integ(c3,k,1+phi,am,INFINITY); double B=Bmin*pow(Bmax/Bmin,.001+.99*U(g)); n++;
  auto Rth=[&](double ac){ if(ac>=am)return exp(-am)*integ(c3,k,1,am,ac)+exp(-ac)*integ(c3,k,1+phi,ac,INFINITY); return exp(-ac-(1+phi)*(am-ac))*integ(c3,k,1+phi,am,INFINITY);};
  double lo=0,hi=am+1;while(Rth(hi)<B&&hi<1e4)hi*=2; for(int i=0;i<200;i++){double z=.5*(lo+hi);if(Rth(z)<B)lo=z;else hi=z;} double ac=.5*(lo+hi);
  double Ep=exp(-ac)*integ(c2,k,1+phi,ac,INFINITY),Cp=exp(-ac)*integ(c3,k,1+phi,ac,INFINITY),E=integ(c2,k,1,0,ac)+Ep; double q=phi*Cp/E,xs=(3*k-q)/(1+3*k),Xh=Cp/Ep; double crit;
  auto age=[&](double x){return x<=xb?0.:log((1-xb)/(1-x))/k;};
  if(ac>=am){double ax=xs<m?age(xs):am; double Dd=exp(-ax)*(integ(c3,k,1,ax,am)-xs*integ(c2,k,1,ax,am)); double EA=exp(-am)*integ(c2,k,1,am,ac)+Ep; crit=xs*(EA-B/Xh)-Dd;}
  else crit=xs*exp(-ac)*integ(c2,k,1+phi,ac,am)-exp(-ac)*integ(c3,k,1+phi,ac,am);
  double p;Sol S; double q2=fixedf(P,1,1/B,p,S); if(isnan(q2)){nan1++;continue;} if(isnan(crit)){nan2++;continue;} string s=pat(S); C[s]++; bool single=(s=="01"||s=="1"); if(single)s1++;
  if(single!=(crit>=0)&&fabs(crit)<=1e-9*xs)close_++; else if(single!=(crit>=0)){bad++; if(s!="0")other++; printf("MISMATCH k=%g phi=%g m=%g xb=%g B=%g pat=%s crit=%g q=%g q2=%g xs=%g ac=%g am=%g\n",k,phi,m,xb,B,s.c_str(),crit,q,q2,xs,ac,am);}
  // sufficient test: uncapped single size
  double l=am,h=am+1;auto Bi=[&](double a){return exp(-am)*integ(c3,k,1,am,a);};while(Bi(h)<B&&h<1e4)h*=2;for(int i=0;i<200;i++){double z=.5*(l+h);if(Bi(z)<B)l=z;else h=z;}
  if(integ(c3,k,1,0,h)-m*integ(c2,k,1,0,h)>=xb*xb*xb/(1+3*k)){hyp++;if(!single&&s!="0")suffbad++;}
 }
 printf("cases %d; nan (nothing tested) %d from the solver, %d from the criterion; compared %d; too close to call %d; mismatches %d; single size best %d; Theorem 3 applies %d, violated outside the mismatches %d; patterns",n,nan1,nan2,n-nan1-nan2,close_,bad,s1,hyp,suffbad);for(auto&x:C)printf(" %s:%d",x.first.c_str(),x.second);puts("");
 return bad>atoi(v[3])||other||suffbad||(nan1+nan2)*100>3*n;}
