// Referee's own certificate, boxes in (c,eps): Dhat <= X(c1) - Y(s=c0*e0, eps=e1). IEEE directed rounding, no TOL.
#include <cfenv>
#include <cstdio>
#include <cmath>
#include <vector>
#include <cstdlib>
#pragma STDC FENV_ACCESS ON
typedef volatile double vd;
static const double L=0.199808674053; // decimal rounding error <3e-17, l*-L=1.3e-13
static double pw(double b,int k){double r=1;while(k){if(k&1){vd t=r*b;r=t;}k>>=1;if(k){vd t=b*b;b=t;}}return r;} // rounding mode of caller, args>=0
double Ylow(double c0,double e0,double e1,double need){
  int K=(int)(6.0/e1)+4; std::vector<double> qk(K+1),ak(K+1),al(K+1),uk(K+1),uu(K+1);
  // down-rounded: s, then q upper; x lower = s/(1+s) increasing in s.
  fesetround(FE_DOWNWARD); vd slo=c0*e0; vd e1sq_d=e1*e1;
  fesetround(FE_UPWARD); vd shi=c0*e0; vd e1sq_u=e1*e1;
  // fix the exact dyadic point s:=slo (allowed: Y increases in s, s<=c0*e0)
  vd s=slo; vd op_u=1+s; vd bu=1-e1sq_d; if(bu>1)bu=1; vd qu=1/ (vd)( (fesetround(FE_DOWNWARD), 1+s) ); // q upper needs up rounding
  fesetround(FE_DOWNWARD); vd op_d=1+s; fesetround(FE_UPWARD); qu=1/op_d;
  // upper of u=q b^k and u^k
  for(int k=0;k<=K;k++){ vd bk=pw(bu,k); vd u=qu*bk; if(u>1)u=1; uu[k]=u; uk[k]=pw(u,k);} 
  fesetround(FE_DOWNWARD); vd ql=1/op_u; vd xl=s*ql; vd bl=1-e1sq_u; if(bl<0)bl=0;
  double tot=0;
  for(int k=0;k<=K;k++){ vd bk=pw(bl,k); vd t=ql*bk; vd a=xl+t; vd A=pw(a,k); vd p=(1+a)*A; 
     fesetround(FE_UPWARD); vd m=(1+uu[k])*uk[k]; fesetround(FE_DOWNWARD);
     vd d=p-m; if(d>0){ vd w=xl*pw(ql,k); vd z=w*d; vd nt=tot+z; tot=nt; } if(tot>need) break; }
  (void)shi; return tot; }
long nb=0,ny=0; int maxd=0;
bool rec(double c0,double c1,double e0,double e1,int d){
  if(d>maxd)maxd=d; if(d>40) {printf("FAIL %g %g %g %g\n",c0,c1,e0,e1);return false;}
  fesetround(FE_DOWNWARD); vd den=1+c1*c1; vd iv=1/den; // lower of 1/(1+c^2): need den up
  fesetround(FE_UPWARD); vd den2=1+c1*c1; fesetround(FE_DOWNWARD); iv=1/den2; fesetround(FE_UPWARD); vd X=1-iv; vd need=X-L;
  if(need<0){nb++;return true;}
  ny++; double y=Ylow(c0,e0,e1,need); fesetround(FE_TONEAREST);
  if(y>need){nb++;return true;}
  if((c1-c0)/c0>(e1-e0)/e0){double m=(c0+c1)/2;return rec(c0,m,e0,e1,d+1)&&rec(m,c1,e0,e1,d+1);} 
  double m=std::sqrt(e0*e1); return rec(c0,c1,e0,m,d+1)&&rec(c0,c1,m,e1,d+1);
}
int main(int ac,char**av){ double E=atof(av[1]); fesetround(FE_TONEAREST);
  double y=Ylow(1.0,1.0,1.0,1e9); fesetround(FE_TONEAREST); printf("Y(1/2,1) low=%.17g (exact value 1/2)\n",y);
  y=Ylow(1.56,0.01,0.01,1e9); fesetround(FE_TONEAREST); printf("Y(c=1.56,eps=.01) low=%.17g\n",y);
  bool ok=rec(0.48999,4.00001,E,1.0,0); printf("%s region c in[.49,4], eps in [%g,1]: boxes %ld, Y evaluations %ld, depth %d\n",ok?"CERTIFIED":"FAILED",E,nb,ny,maxd);}
