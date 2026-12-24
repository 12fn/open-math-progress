// Lemma A of certificate/README.md, first program, part 2: rho >= 1+mu, where mu = 1/m.
// Mode 2: mu = 1/2. Mode 3: mu any real number in [0,1/3]. Variables mu, t in [0,1] with 1/rho = t/(1+mu), and v = 1-x in [0,2].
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
long cnt[7]; 
// returns piece number, 0 if undecided
int test(I mu,I t,I v){
  I one(1.0),two(2.0),M=one/(one+mu); if(M.b>1)M.b=1;
  I w=t*M, x=one-v, w2=sq(w), p0=sq(one+w), k1=one+w2-mu*w, k=k1+mu*w*v;
  I nu=I(4.0)-w2/two, g=I(dn(G_FACTOR),up(G_FACTOR))*nu*(I(dn(0.9682),up(0.9682))-I(dn(0.0783),up(0.0783))*nu);
  I Th=I(3.0)*g*w2*p0/(k*(k+two*p0));
  I pi=one-v/(one+w), pi2=sq(pi);
  I h=Th*pi2; if(h.a>=1) return 1;                       // piece T
  I be=w*v/k1; if(be.a<0) be.a=0; I L=two*I(Llo(mu.b,be.a),Lhi(mu.a,be.b)); // (2/mu) ln(k/k1)
  if(Th.a>0){ I F3=one-h+ln(Th)-L; if(F3.a>=0) return 2; }   // piece F3
  if(pi.a>1e-6){ // piece N (near v=0): 2G(1)-2G(x) >= v*(2(1-t)/((1+w)k1)+v/p0) beats Y/p0*(1/pi^2-Theta), Y<=v(2-v)
    I n=two*(one-t)/((one+w)*k1)+v/p0-(two-v)/p0*(one/pi2-Th); if(n.a>=0) return 6; }
  I lam=two+mu;
  if(Th.b<=1){ // piece f~ : f nonincreasing for all Y<=1-x^2, value there = v w^2 f~
    I ft=I(3.0)*g*(two-v)/(k*(k+two*p0))-two*lam/(k1*p0)+two*v/sq(p0)+I(8.0)*w*sq(v)/(I(3.0)*p0*p0*p0)+mu*v/sq(k1)-two*sq(mu)*w*sq(v)/(I(3.0)*k1*k1*k1);
    if(ft.a>=0) return 3;
    // corner v=2, w=0: f~ = (2-v)*A + w*B
    I a=one/p0,b=one/k1,q3=I(3.0);
    I A=q3*g/(k*(k+two*p0))-two*sq(a)-mu*sq(b)-(two+v)*w*(I(8.0)*a*a*a/q3-two*sq(mu)*b*b*b/q3);
    I B=two*lam*a*b*(mu*b-two*a)+I(32.0)*a*a*a/q3-I(8.0)*sq(mu)*b*b*b/q3;
    if(A.a>=0&&B.a>=0) return 3; }
  I Y=imin(v*(two-v),sq(M)); if(Y.a<0)Y.a=0; 
  I q=pi2+Y/p0;                                         // P/P0 at Ymax
  if((Th*q).b<=1){ I f=Th*Y/p0-ln(q)-L; if(f.a>=0) return 4;  // piece E, direct
    // same with v factored, valid if Ymax=1-x^2 on the box
    if((v*(two-v)).b<=sq(M).a){
      I ft=I(3.0)*g*(two-v)/(k*(k+two*p0))-two*lam/(k1*p0)+two*v/sq(p0)+I(8.0)*w*sq(v)/(I(3.0)*p0*p0*p0)+mu*v/sq(k1)-two*sq(mu)*w*sq(v)/(I(3.0)*k1*k1*k1);
      if(ft.a>=0) return 5; } }
  return 0;}
long nbox=0,maxd=0; bool ok=true;
void rec(I mu,I t,I v,int d){
  nbox++; if(d>maxd)maxd=d;
  int r=test(mu,t,v); if(r){cnt[r]++;return;}
  if(d>60||nbox>400000000L){ if(ok) printf("FAIL mu[%g,%g] t[%g,%g] v[%g,%g]\n",mu.a,mu.b,t.a,t.b,v.a,v.b); ok=false; return;} if(!ok) return;
  double a=(mu.b-mu.a)*1.0,b=t.b-t.a,c=(v.b-v.a)*0.7;
  if(a>=b&&a>=c){double m=(mu.a+mu.b)/2;rec(I(mu.a,m),t,v,d+1);rec(I(m,mu.b),t,v,d+1);}
  else if(b>=c){double m=(t.a+t.b)/2;rec(mu,I(t.a,m),v,d+1);rec(mu,I(m,t.b),v,d+1);}
  else{double m=(v.a+v.b)/2;rec(mu,t,I(v.a,m),d+1);rec(mu,t,I(m,v.b),d+1);}
}
int main(int c,char**a){
  I mu=(c>1&&a[1][0]=='3')?I(0,up(1.0/3)):I(0.5);
  rec(mu,I(0,1),I(0,2),0);
  printf("%s mu in [%.17g,%.17g]: boxes %ld, depth %ld; pieces T %ld, F3 %ld, f~(Theta<=1) %ld, E %ld, E/v %ld, N %ld\n",ok?"PROVED":"NOT PROVED",mu.a,mu.b,nbox,maxd,cnt[1],cnt[2],cnt[3],cnt[4],cnt[5],cnt[6]);
}
