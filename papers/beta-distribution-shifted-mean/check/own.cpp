// Second program, by the referee session. Same inequality as cert.cpp, written from the formulas and not from cert.cpp.
// Differences: rounding mode of the processor (upward; an interval is stored as (-lo,hi)); own exponential function (Taylor
// polynomial and 8 squarings), so nothing is assumed about the C library; the test is  int weight*(T1 + j*G) > 0  without a
// quotient of two enclosures; bounds for p and r from the ends of each cell, because both are monotone.
// Arguments: mode (1: b > 1, 0: b < 1), lowest u, X from, X to, step in X, cells for M, cells for T1 and j, depth.
// It ends with CLOSED or NOT CLOSED. Only this heading was changed for the repository.
#include <cstdio>
#include <cstdlib>
#include <cfenv>
#include <cmath>
#include <vector>
using namespace std;
struct I{double n,b;};                       // [-n,b]
static inline I pt(double x){return {-x,x};}
static inline I mk(double lo,double hi){return {-lo,hi};}
static inline double lo(I x){return -x.n;} static inline double hi(I x){return x.b;}
static inline I operator+(I x,I y){return {x.n+y.n,x.b+y.b};}
static inline I operator-(I x,I y){return {x.n+y.b,x.b+y.n};}
static inline double mx(double a,double b){ if(a!=a||b!=b){puts("NaN");exit(2);} return a>b?a:b;}
static inline double mn(double a,double b){ if(a!=a||b!=b){puts("NaN");exit(2);} return a<b?a:b;}
static inline I operator*(I x,I y){ double a=-x.n,c=-y.n; // all products rounded up
  double h=mx(mx(a*c,a*y.b),mx(x.b*c,x.b*y.b)); double l=mx(mx(x.n*c,x.n*y.b),mx((-x.b)*c,(-x.b)*y.b)); return {l,h};}
static inline I inv(I x){ if(!(x.n<0)){puts("inv");exit(2);} return {(-1.0)/x.b, 1.0/(-x.n)};}   // x>0
static inline I operator/(I x,I y){return x*inv(y);}
static I ratio(double p,double q){return pt(p)/pt(q);}
static double FI[12]; static I IF[12];
static I Em(I x){ // e^{-x}, 0<=x<=16
  if(lo(x)<0||hi(x)>16){puts("Em");exit(2);}
  I r[2]; for(int s=0;s<2;s++){ double t=(s?hi(x):lo(x))/256; I y=pt(-t); I h=IF[10]; for(int k=9;k>=0;k--) h=IF[k]+y*h; // |y|<=1/16, remainder <= (1/16)^11/11! < 1.5e-21
    h=h+mk(-2e-21,2e-21); for(int k=0;k<8;k++) h=h*h; r[s]=h;} return mk(lo(r[1]),hi(r[0]));}
static I Phi(double x){ // (1-e^-x)/x at a point
  if(x<0.5){ I X=pt(-x),h=pt(0); // sum_{k<=9} (-x)^k/(k+1)! ; alternating, remainder in [0, x^10/11!]
    for(int k=9;k>=0;k--) h=IF[k+1]+X*h; double t=x*x;t=t*t*x; t=t*t*hi(IF[11]); return h+mk(0,t);}
  return (pt(1)-Em(pt(x)))/pt(x);}
static I C1,C3,C5,C7,C9,C11,D2,D4,D6,D8,D10;
static I l1(double x){ I X=pt(x); if(x<=1){I y=X*X; I s=X*(C1-y*(C3-y*(C5-y*(C7-y*C9)))); I t=C11; for(int k=0;k<11;k++) t=t*X; return mk(lo(s-t),hi(s));}
  I e=Em(X); return pt(.5)+e/(pt(1)-e)-inv(X);}
static I lp1(double x){ I X=pt(x); if(x<=1){I y=X*X; I s=C1-y*(D2-y*(D4-y*(D6-y*D8))); I t=D10; for(int k=0;k<10;k++) t=t*X; return mk(lo(s-t),hi(s));}
  I e=Em(X),d=pt(1)-e; return inv(X*X)-e/(d*d);}
static double kap(double h,double q,bool up){ // bound of the root of k+h(1-e^-k)=q ; h>=0
  if(q<=0) return 0; double k=q/(1+h); for(int i=0;i<40;i++){double e=exp(-k),n=k-(k+h*(1-e)-q)/(1+h*e); if(!(n>0)) n=k/2; if(fabs(n-k)<1e-14*k) {k=n;break;} k=n;}
  double d=1e-13; for(int i=0;i<40;i++,d*=4){ double c=up?k*(1+d)+1e-14*d:k*(1-d); if(up&&c>=q) return q; if(!up&&c<=0) return 0;
    I g=pt(c)+pt(h)*(pt(1)-Em(pt(c))); if(up? lo(g)>=q : hi(g)<=q) return c;} return up?q:0;}
static int N=64,NS=128; static int mode; // mode 1: b>1 ; mode 0: b<1
struct Row{vector<I> mu,e;};               // at X (a double) and v=i/N
static Row row(double X,int n){Row r; r.mu.resize(n+1); r.e.resize(n+1); for(int i=0;i<=n;i++){double v=double(i)/n; double wl=-((-X)*v),wh=X*v; I w=mk(wl,wh); // X*v
    r.e[i]=Em(w); I f=mk(lo(Phi(wh)),hi(Phi(wl))); r.mu[i]=pt(v)*f;} return r;}
static I uw(double u0,double u1,double x0,double x1){return mk(-((-u0)*x0),u1*x1);}
// T1=int v(1-v)(-g'')(Xv)dv , j=int (1-v) g'(Xv) dv, boxes X,u
static void TJ(I X,I u,I&T,I&j){ T=pt(0); j=pt(0); static Row A,B; A=row(lo(X),NS);B=row(hi(X),NS); I d=pt(.5)-u; I h=pt(1.0/NS);
  vector<I> la(NS+1),lpa(NS+1); // l at (X.lo,v_i) lower and (X.hi,v_i) upper
  for(int i=0;i<=NS;i++){double v=double(i)/NS; double wl=-((-lo(X))*v),wh=hi(X)*v; la[i]=mk(lo(l1(wl)),hi(l1(wh))); lpa[i]=mk(lo(lp1(wh)),hi(lp1(wl)));}
  for(int i=0;i<NS;i++){ double v0=double(i)/NS,v1=double(i+1)/NS; I V=mk(v0,v1),O=mk(1-v1,1-v0);
    // E = e^{-u x}/Phi(x), log derivative 1/2-u-l
    I l=mk(lo(la[i]),hi(la[i+1])),lp=mk(lo(lpa[i+1]),hi(lpa[i]));
    double wl=-((-lo(X))*v0),wh=hi(X)*v1; I E=Em(uw(lo(u),hi(u),wl,wh))/mk(lo(Phi(wh)),hi(Phi(wl)));
    I dl=d-l; double m=mx(fabs(lo(dl)),fabs(hi(dl))),k=(lo(dl)<=0&&hi(dl)>=0)?0:mn(fabs(lo(dl)),fabs(hi(dl))); I sq=mk(-((-k)*k),m*m);
    // v(1-v) exact range on the cell (NS even, so 1/2 is a cell end)
    double q0=v0*(1-v0),q1=v1*(1-v1); I VO=mk(mn(q0,q1),mx(q0,q1));
    T=T+h*(VO*(E*(lp-sq))); j=j+h*(O*(E*dl)); } }
static double S(I X,I z,I u,I T,I j){ static Row A,B; A=row(lo(X),N);B=row(hi(X),N); double jl=mx(lo(j),0),jh=mx(hi(j),0);
  vector<double> kl(N+1),kh(N+1),rl(N+1),rh(N+1),pl(N+1),ph(N+1); double qa=-((-lo(z))*lo(X)),qb=hi(z)*hi(X);
  for(int i=0;i<=N;i++){ double v=double(i)/N,o=1-v;
    if(i==0){kl[i]=0;rl[i]=0;pl[i]=0;} else {double h=hi(pt(o)/pt(lo(B.mu[i]))); kl[i]=kap(h,qa,false); rl[i]=lo(inv(pt(1)+pt(h)*pt(hi(Em(pt(kl[i])))))); pl[i]=lo(inv(pt(1)+pt(o)*pt(hi(A.e[i]))/pt(lo(A.mu[i]))));}
    if(i==0){kh[i]=0;rh[i]=0;ph[i]=0;} else {double h=lo(pt(o)/pt(hi(A.mu[i]))); if(h<0)h=0; kh[i]=kap(h,qb,true); rh[i]=mn(1,hi(inv(pt(1)+pt(h)*pt(lo(Em(pt(kh[i]))))))); ph[i]=mn(1,hi(inv(pt(1)+pt(o)*pt(lo(B.e[i]))/pt(hi(B.mu[i])))));}
  }
  I s=pt(0); I c=pt(1)-u; for(int i=0;i<N;i++){ double v0=double(i)/N,v1=double(i+1)/N; double r0=rl[i],r1=mx(rh[i+1],r0),p0=pl[i],p1=mx(ph[i+1],p0);
    I D=mk(lo(B.mu[i]),hi(A.mu[i+1]))+mk(1-v1,1-v0)*mk(lo(Em(pt(kh[i+1]))),hi(Em(pt(kl[i])))); 
    // r(1-r), p(c-p), r(2-3r) are concave: minimum at an end
    I a=pt(r0)*(pt(1)-pt(r0)),b=pt(r1)*(pt(1)-pt(r1)); I R=mk(mx(0,mn(lo(a),lo(b))),(r0<=.5&&r1>=.5)?.25:mx(hi(a),hi(b)));
    I W=Em(uw(lo(u),hi(u),-((-lo(X))*v0),hi(X)*v1))*R/D;
    double g1=mn(lo(pt(p0)*(c-pt(p0))),lo(pt(p1)*(c-pt(p1)))), g2=mn(lo(pt(r0)*(pt(2)-pt(3)*pt(r0))),lo(pt(r1)*(pt(2)-pt(3)*pt(r1))));
    double G=lo(pt(g1)+z*pt(g2)); double t=lo(pt(lo(T))+pt(G>=0?jl:jh)*pt(G)); s=s+pt(t>=0?mx(lo(W),0):hi(W))*pt(t); }
  return lo(s); }
static bool P0big(I X,I u){ const int n=1024; I s=pt(0); double x0=lo(X),x1=hi(X); for(int i=0;i<n;i++){double v0=double(i)/n,v1=double(i+1)/n; // e at right end, denominator at left end
    I den=pt(1-v0)+pt(v0)*pt(hi(Phi(-((-x0)*v0)))); s=s+pt(lo(Em(pt(hi(pt(hi(u))*pt(x1)*pt(v1))))/den))*pt(1.0/n);} return lo(s)>1;}
static bool J1big(I X,I u){ const int n=1024; I s=pt(0); double x0=lo(X),x1=hi(X); for(int i=0;i<n;i++){ double a=double(i)/n,b=double(i+1)/n; // int e^{-uXs} Phi(X(1-s)) ds > Phi(X)
    s=s+pt(lo(Em(pt(hi(pt(hi(u))*pt(x1)*pt(b))))))*pt(lo(Phi(x1*(1-a))))*pt(1.0/n);} return lo(s)>hi(Phi(x0));}
static bool easy(I X,I u){ if(mode){return lo(u)>=hi(pt(.5)-l1(lo(X)));} // u >= A(X), A decreasing
  return hi(Em(pt(-((-lo(u))*lo(X)))))<=lo(Phi(lo(X))) && lo(X)>0;}    // u >= G(X), G decreasing
static long nb,nQ,nE,nX;
static bool rec(I X,I z,I u,int dep,int st){ // st: 0 = X,u tests still to be done
  static vector<int> dummy; nb++; I T,j; if(easy(X,u)){nE++;return true;}
  if(mode?(hi(u)<0.4&&P0big(X,u)):J1big(X,u)){nX++;return true;}
  TJ(X,u,T,j); if(hi(j)<0){nX++;return true;}  // J_0<0: excluded
  if(S(X,z,u,T,j)>0){nQ++;return true;}
  if(dep==0){printf("FAIL X=[%.17g,%.17g] z=[%g,%g] u=[%g,%g]\n",lo(X),hi(X),lo(z),hi(z),lo(u),hi(u));return false;}
  double a=(hi(X)-lo(X))/2,b=(hi(z)-lo(z))/6,c=(hi(u)-lo(u))*1.5;
  if(a>=b&&a>=c){double m=(lo(X)+hi(X))/2;return rec(mk(lo(X),m),z,u,dep-1,0)&&rec(mk(m,hi(X)),z,u,dep-1,0);}
  if(c>=b){double m=(lo(u)+hi(u))/2;return rec(X,z,mk(lo(u),m),dep-1,0)&&rec(X,z,mk(m,hi(u)),dep-1,0);}
  double m=(lo(z)+hi(z))/2;return rec(X,mk(lo(z),m),u,dep-1,1)&&rec(X,mk(m,hi(z)),u,dep-1,1);}
int main(int ac,char**av){ fesetround(FE_UPWARD); volatile double one=1,three=3; if(!((one/three)>0.333333333333333314829616256247)){puts("rounding");return 2;}
  IF[0]=pt(1); for(int k=1;k<12;k++) IF[k]=IF[k-1]/pt(k);
  C1=ratio(1,12);C3=ratio(1,720);C5=ratio(1,30240);C7=ratio(1,1209600);C9=ratio(1,47900160);C11=ratio(691,1307674368000.);
  D2=ratio(3,720);D4=ratio(5,30240);D6=ratio(7,1209600);D8=ratio(9,47900160);D10=ratio(691*11.,1307674368000.);
  mode=atoi(av[1]); double u0=atof(av[2]),X0=atof(av[3]),X1=atof(av[4]),st=atof(av[5]); N=atoi(av[6]); NS=atoi(av[7]); int dep=atoi(av[8]);
  if(ac>10){double x=atof(av[9]),z=atof(av[10]),u=atof(av[11]); I T,j; TJ(pt(x),pt(u),T,j); printf("T1 [%.10f,%.10f] j [%.10f,%.10f] S lower %.8f\n",lo(T),hi(T),lo(j),hi(j),S(pt(x),pt(z),pt(u),T,j)); return 0;}
  printf("mode %d u>=%.17g X in [%g,%g] N=%d\n",mode,u0,X0,X1,N);
  if(mode){ // P(0,X)>1 at X1, u=1/X1 (then for all X>=X1, u<=1/X)
    printf("P(0,X1)>1 at u=1/X1: %d\n",(int)P0big(pt(X1),pt(hi(inv(pt(X1))))));} else printf("u0>=G(X1): %d\n",(int)easy(pt(X1),pt(u0)));
  bool ok=true; const int nu=8,nz=4; for(double x=X0;x<X1&&ok;x+=st){ double y=x+st<X1?x+st:X1; for(int k=0;k<nu&&ok;k++){ double a=u0+(.5-u0)*k/nu,b=k==nu-1?.5:u0+(.5-u0)*(k+1)/nu; for(int m=0;m<nz&&ok;m++) ok=rec(mk(x,y),mk(double(m)/nz,double(m+1)/nz),mk(a,b),dep,0);} 
    if(fmod(y,.5)==0||!ok||y==X1) {printf("X<=%.4f ok=%d boxes=%ld Q=%ld easy=%ld excluded=%ld\n",y,ok,nb,nQ,nE,nX);fflush(stdout);} }
  puts(ok?"CLOSED":"NOT CLOSED"); }
