// Lemma A of certificate/README.md, first program, part 1: rho <= 1+mu, where mu = 1/m is any real number in [0,1/2].
// Mode a: rho = t in [0,1]. Mode b: rho = 1+mu*t, t in [0,1]. Variables mu, t and x in [-1,1].
// Interval arithmetic with outward rounding (nextafter). The logarithms of the C library are widened by 4 units in the last place.
// G_FACTOR is 1. Compiled with -DG_FACTOR=0.9 (a planted error: a smaller right side) the program must say NOT PROVED.
#ifndef G_FACTOR
#define G_FACTOR 1
#endif
#include <cstdio>
#include <cmath>
#include <vector>
#include <algorithm>
#include <cstring>
using namespace std;
static inline double dn(double x){return nextafter(x,-INFINITY);} static inline double up(double x){return nextafter(x,INFINITY);}
struct I{double a,b; I(double x=0):a(x),b(x){} I(double x,double y):a(x),b(y){}};
I operator+(I x,I y){return I(dn(x.a+y.a),up(x.b+y.b));}
I operator-(I x,I y){return I(dn(x.a-y.b),up(x.b-y.a));}
I operator*(I x,I y){double p=x.a*y.a,q=x.a*y.b,r=x.b*y.a,s=x.b*y.b;return I(dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s))));}
I operator/(I x,I y){ if(!(y.a>0)) return I(-INFINITY,INFINITY); double p=x.a/y.a,q=x.a/y.b,r=x.b/y.a,s=x.b/y.b;return I(dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s))));}
I sq(I x){double p=x.a*x.a,q=x.b*x.b;double h=up(max(p,q));double l=(x.a<=0&&x.b>=0)?0:max(0.0,dn(min(p,q)));return I(l,h);}
I ln(I x){ // libm log is accurate to 1 ulp; widen by 4 ulp
  double l=x.a>0?log(x.a):-INFINITY,h=log(x.b); for(int i=0;i<4;i++){l=dn(l);h=up(h);} return I(l,h);}
I imin(I x,I y){return I(min(x.a,y.a),min(x.b,y.b));}
// L(mu,b)=ln(1+mu b)/mu for b>=0: increasing in b, decreasing in mu, L(0,b)=b
double Llo(double mu,double b){ if(mu==0) return b; double z=log1p(dn(mu*b)); for(int i=0;i<4;i++) z=dn(z); return dn(z/mu);}
double Lhi(double mu,double b){ if(mu==0) return b; double z=log1p(up(mu*b)); for(int i=0;i<4;i++) z=up(z); return min(b,up(z/mu));}

// for any sign of b, ln(1+mu b)/mu is decreasing in mu, increasing in b, limit b at mu=0
I LL(I mu,I b){ // enclosure of (1/mu) ln(1+mu b)
  double lo,hi;
  {double m=mu.b; double y=dn(1+dn(m*b.a)); if(!(y>0)) lo=-INFINITY; else {double z=log1p(dn(m*b.a)); for(int i=0;i<4;i++) z=dn(z); lo=dn(z/m);} }
  hi=b.b; if(mu.a>0){double z=log1p(up(mu.a*b.b)); for(int i=0;i<4;i++) z=up(z); hi=min(hi,up(z/mu.a));}
  return I(lo,hi);}
long cnt[4]; char mode;
int test(I mu,I t,I x){
  I one(1.0),two(2.0),M=one/(one+mu); if(M.b>1)M.b=1;
  I r=mode=='a'?t:one+mu*t, r2=sq(r), P0=sq(one+r), Ks=one+M*r2;
  I nu=mode=='a'?two+I(1.5)*r2:I(4.0)-one/(two*r2);
  I g=I(dn(G_FACTOR),up(G_FACTOR))*nu*(I(dn(0.9682),up(0.9682))-I(dn(0.0783),up(0.0783))*nu);
  I K=one+r2-mu*r*x, S=r*(M*r-x)/Ks, pi=(one+r*x)/Ks, pi2=sq(pi);
  I Th=I(3.0)*g*sq(Ks)/(K*(K+two*P0)), h=Th*pi2;
  if(h.a>=1) return 1;                                   // piece T
  I L=two*LL(mu,S);
  if(Th.a>0){ I F3=one-h+ln(Th)-L; if(F3.a>=0) return 2; }  // piece F3
  I Y=imin(one-sq(x),sq(M)); if(Y.a<0)Y.a=0;
  I e=r2*Y/sq(Ks), q=pi2+e;
  if((Th*q).b<=1 && q.b>0){ I f=Th*e-ln(q)-L; if(f.a>=0) return 3; } // piece E
  return 0;}
long nbox=0,maxd=0; bool ok=true;
void rec(I mu,I t,I v,int d){
  nbox++; if(d>maxd)maxd=d;
  int r=test(mu,t,v); if(r){cnt[r]++;return;}
  if(d>60||nbox>400000000L){ if(ok) printf("FAIL mu[%g,%g] t[%g,%g] x[%g,%g]\n",mu.a,mu.b,t.a,t.b,v.a,v.b); ok=false; return;} if(!ok) return;
  double a=(mu.b-mu.a),b=t.b-t.a,c=(v.b-v.a);
  if(a>=b&&a>=c){double m=(mu.a+mu.b)/2;rec(I(mu.a,m),t,v,d+1);rec(I(m,mu.b),t,v,d+1);}
  else if(b>=c){double m=(t.a+t.b)/2;rec(mu,I(t.a,m),v,d+1);rec(mu,I(m,t.b),v,d+1);}
  else{double m=(v.a+v.b)/2;rec(mu,t,I(v.a,m),d+1);rec(mu,t,I(m,v.b),d+1);}
}
int main(int c,char**a){
  mode=(c>1)?a[1][0]:'a';
  rec(I(0,0.5),I(0,1),I(-1,1),0);
  printf("%s mode %c, mu in [0,1/2]: boxes %ld, depth %ld; pieces T %ld, F3 %ld, E %ld\n",ok?"PROVED":"NOT PROVED",mode,nbox,maxd,cnt[1],cnt[2],cnt[3]);
}
