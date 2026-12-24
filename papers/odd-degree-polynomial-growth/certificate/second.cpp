// Lemma A of certificate/README.md, second program: written separately, before the first one was read.
// Own interval class (every result is widened by a relative 2.3e-16), own subdivision, and other formulas near the points of equality.
// Boxes in (mu,rho,x) for rho <= 1+mu, and in (mu, w = 1/rho, v = 1-x) for rho >= 1+mu, where mu = 1/m.
// Usage: second REGION MU0 MU1 R0 R1 DEPTH [x], where the last argument sets MU1 to 1/3, rounded up.
// G_FACTOR is 1. Compiled with -DG_FACTOR=0.9 (a planted error: a smaller right side) the program must say FAILED.
#ifndef G_FACTOR
#define G_FACTOR 1
#endif
#include <cstdio>
#include <cmath>
#include <cstdlib>
#include <algorithm>
using namespace std;
struct I{double a,b;};
static inline double dn(double x){return x-fabs(x)*2.3e-16-1e-300;}
static inline double up(double x){return x+fabs(x)*2.3e-16+1e-300;}
static inline I operator+(I p,I q){return{dn(p.a+q.a),up(p.b+q.b)};}
static inline I operator-(I p,I q){return{dn(p.a-q.b),up(p.b-q.a)};}
static inline I operator*(I p,I q){double c[4]={p.a*q.a,p.a*q.b,p.b*q.a,p.b*q.b};return{dn(min(min(c[0],c[1]),min(c[2],c[3]))),up(max(max(c[0],c[1]),max(c[2],c[3])))};}
static inline I operator/(I p,I q){ if(!(q.a>0||q.b<0)) return{-INFINITY,INFINITY}; I r={dn(1/q.b),up(1/q.a)};return p*r;}
static inline I C(double c){return{c,c};}            // exact constants only
static inline I Q(double n,double d){return C(n)/C(d);}
static inline I sq(I p){ if(p.a>=0)return{dn(p.a*p.a),up(p.b*p.b)}; if(p.b<=0)return{dn(p.b*p.b),up(p.a*p.a)}; return{0,up(max(p.a*p.a,p.b*p.b))};}
static inline double lgd(double x){double l=log(x);return l-fabs(l)*1e-15-1e-300;}
static inline double lgu(double x){double l=log(x);return l+fabs(l)*1e-15+1e-300;}
static inline I ln(I p){return{p.a>0?lgd(p.a):-INFINITY,p.b>0?lgu(p.b):-INFINITY};}
static inline I mn(I p,I q){return{min(p.a,q.a),min(p.b,q.b)};}
// ln(1+mu c)/mu : increasing in c, decreasing in mu; value c at mu=0
static inline double Lhi(I mu,double c){ if(mu.a<=0) return c; I t=ln(C(1)+C(mu.a)*C(c))/C(mu.a); return min(t.b,c);}
static inline I Nu2g(I nu){ return Q(int(1000*G_FACTOR+.5),1000)*nu*(Q(9682,10000)-Q(783,10000)*nu);} // g increasing for nu<6.18
static inline I g_(I nu){ I lo=Nu2g({nu.a,nu.a}),hi=Nu2g({nu.b,nu.b}); return{lo.a,hi.b};}
long cnt[5]; long nb=0,maxd=0; int fail=0;
static bool core(I th,I pi2,I qs,I dq,double Jhi){ // tests T,F3,E ; qs=q at Y*, dq=qs-pi2
  if((th*pi2).a>=1){cnt[0]++;return true;}
  I l=ln(th); double f3=dn(dn(dn(1-(th*pi2).b)+l.a)-Jhi);
  if(th.a>0&&f3>=0){cnt[1]++;return true;}
  if((th*qs).b<=1){ double e=dn(dn((th*dq).a-ln(qs).b)-Jhi); if(e>=0){cnt[2]++;return true;} }
  return false;
}
static bool test1(I mu,I r,I x){ // rho<=1+mu
  I one=C(1); I u1=r/(one+mu); I s=one+r*u1; // s=1+rho u=K_u
  I W=sq(s),P0=sq(one+r),K=one+sq(r)-mu*r*x;
  I nu=(r.b<=1)?C(2)+C(1.5)*sq(r):C(4)-C(0.5)/sq(r);
  I g=g_(nu); I th=C(3)*g*W/(K*(K+C(2)*P0));
  I pi2=sq(one+r*x)/W; I Y=mn(one-sq(x),sq(one/(one+mu))); if(Y.a<0)Y.a=0;
  I dq=sq(r)*Y/W; I qs=pi2+dq; I de=(r*(u1-x))/s;
  return core(th,pi2,qs,dq,up(2*Lhi(mu,de.b)));
}
static bool tauS(I mu,I w,I v,I k,I k1,I p0,I g,I t,int d){
  I one=C(1),two=C(2);
  I ka=(two*(one+w)-v-t*(two-v))/p0; // =2w+(1-t)(2-v) exactly
  I ka2=(two*w+(one-t)*(two-v))/p0; ka={max(ka.a,ka2.a),min(ka.b,ka2.b)}; if(ka.a<0)ka.a=0;
  I c=v*ka; I c1=mu*v*w/k1;
  I e=C(3)*g*sq(w)*t*(two-v)/(k*(k+two*p0)) + ka*(one+c/two+sq(c)/C(3)) - two*w/k1*(one-c1/two+sq(c1)/C(3));
  if(e.a>=0) return true;
  // factored form in tau: e = first + 2w(1/p0-1/k1) + (1-t)(2-v)/p0 + ka(c/2+c^2/3) + 2w/k1*(c1/2-c1^2/3)
  I e2=C(3)*g*sq(w)*t*(two-v)/(k*(k+two*p0)) - two*(two+mu)*sq(w)/(k1*p0)+(one-t)*(two-v)/p0+ka*(c/two+sq(c)/C(3))+two*w/k1*(c1/two-sq(c1)/C(3));
  if(e2.a>=0) return true;
  if(d==0) return false; double m=.5*(t.a+t.b);
  return tauS(mu,w,v,k,k1,p0,g,{m,t.b},d-1)&&tauS(mu,w,v,k,k1,p0,g,{t.a,m},d-1);
}
// dual numbers in w, for a mean value form of f~ = F(1-x^2)/(v w^2) at w=0
struct D{I f,d;};
static D operator+(D p,D q){return{p.f+q.f,p.d+q.d};} static D operator-(D p,D q){return{p.f-q.f,p.d-q.d};}
static D operator*(D p,D q){return{p.f*q.f,p.d*q.f+p.f*q.d};} static D operator/(D p,D q){I r=p.f/q.f;return{r,(p.d-r*q.d)/q.f};}
static D K0(I c){return{c,{0,0}};}
static D ft(I mu,I w,I v){
  D W={w,{1,1}},one=K0(C(1)),two=K0(C(2)),M=K0(mu),V=K0(v),th3=K0(C(3));
  D p0=(one+W)*(one+W),k1=one+W*W-M*W,k=k1+M*W*V,nu=K0(C(4))-W*W/two,g=K0(Q(int(1000*G_FACTOR+.5),1000))*nu*(K0(Q(9682,10000))-K0(Q(783,10000))*nu);
  return th3*g*(two-V)/(k*(k+two*p0))-two*(two+M)/(k1*p0)+two*V/(p0*p0)+M*V/(k1*k1)+W*V*V*(K0(C(8))/(th3*p0*p0*p0)-two*M*M/(th3*k1*k1*k1));
}
static bool cornerF(I mu,I w,I v){
  D a=ft(mu,w,v); if(a.f.a>=0) return true;
  D h=ft(mu,{0,w.b},v); // f~(w,v)=f~(0,v)+w*d ; f~(0,v)=(2-v)(g(4)-2-mu)
  I g4=g_(C(4)); return (g4-C(2)-mu).a>=0 && h.d.a>=0; // both summands are products of numbers >=0
}
static bool test2(I mu,I w,I v){ // w=1/rho, x=1-v
  I one=C(1),two=C(2),x=one-v; I p0=sq(one+w),k1=one+sq(w)-mu*w,k=k1+mu*w*v;
  I nu=C(4)-C(0.5)*sq(w),g=g_(nu); I th=C(3)*g*sq(w)*p0/(k*(k+two*p0));
  I pi2=sq(w+x)/p0; I Ya=v*(two-v); if(Ya.a<0)Ya.a=0; I Yb=sq(one/(one+mu)); I Y=mn(Ya,Yb);
  I dq=Y/p0; I qa=one-two*w*v/p0; I qs=mn(qa,pi2+Yb/p0); I de=w*v/k1;
  if(core(th,pi2,qs,dq,up(2*Lhi(mu,de.b)))) return true;
  if(th.b<=1&&cornerF(mu,w,v)){cnt[4]++;return true;}
  if(tauS(mu,w,v,k,k1,p0,g,{0,1},6)){cnt[3]++;return true;}
  return false;
}
static void rec(int reg,I mu,I r,I x,int d){
  if(fail>5)return;
  if(reg==1&& r.a>1&&r.a>1+mu.b) return;
  nb++;
  if(reg==2){ I t=r*(C(1)+mu); if(t.a>1) return; }
  bool ok= reg==1?test1(mu,r,x):test2(mu,r,x);
  if(ok)return;
  if(d==0){fail++;printf("FAIL reg%d mu[%.9g,%.9g] r[%.9g,%.9g] x[%.9g,%.9g]\n",reg,mu.a,mu.b,r.a,r.b,x.a,x.b);return;}
  double dm=(mu.b-mu.a)*1.0,dr=(r.b-r.a)*2,dx=(x.b-x.a);
  if(dm>=dr&&dm>=dx){double m=.5*(mu.a+mu.b);rec(reg,{mu.a,m},r,x,d-1);rec(reg,{m,mu.b},r,x,d-1);}
  else if(dr>=dx){double m=.5*(r.a+r.b);rec(reg,mu,{r.a,m},x,d-1);rec(reg,mu,{m,r.b},x,d-1);}
  else{double m=.5*(x.a+x.b);rec(reg,mu,r,{x.a,m},d-1);rec(reg,mu,r,{m,x.b},d-1);}
}
int main(int c,char**v){
  int reg=atoi(v[1]); double a=atof(v[2]),b=atof(v[3]),r0=atof(v[4]),r1=atof(v[5]); int d=atoi(v[6]);
  I mu={a,b}; if(c>7){ mu=Q(1,3); mu.a=a; } // mu upper end 1/3 rounded up
  if(reg==1) rec(1,mu,{r0,r1},{-1,1},d); else rec(2,mu,{r0,r1},{0,2},d);
  printf("reg%d mu[%.17g,%.17g] r[%g,%g]: %s boxes=%ld T=%ld F3=%ld E=%ld S=%ld ftilde=%ld\n",reg,mu.a,mu.b,r0,r1,fail?"FAILED":"PROVED",nb,cnt[0],cnt[1],cnt[2],cnt[3],cnt[4]);
}
