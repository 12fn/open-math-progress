// Copied from ../../two-window-treatment-split/audit-opus-2/edge_enclosure.cpp; two changes: exp outside its range makes the step fail instead of ending the run, and the number NW of Taylor steps per window and NG (first step 1/NG of each one-day gap, then doubling up to 1/16; all times are exact dyadics) are build options
// (steps must be a power of two so that i/NW and 1/NG are exact). For E2 and R1: g++ -std=c++17 -O2 -ffp-contract=off -DNW=16
#ifndef NG
#define NG 16
#endif
#ifndef NQ
#define NQ 8
#endif
#ifndef NW
#define NW 8
#endif
// Independent referee program: rigorous bounds on the three edges of {D1,D2>=0, D1+D2<=3} and at one interior point.
// N=2, windows [0,l],[1,1+l], l=1/50, K=1. State: x=ln n1, y=ln n2, and zx,zy = derivatives along the edge parameter u.
// On an edge cell u0+[-w,w]: (value at the midpoint, tight) + [-w,w]*(enclosure of the derivative over the whole cell).
// Interval arithmetic: every operation is rounded outward with nextafter (valid for IEEE +,-,*,/ rounded to nearest).
// exp is computed by our own interval Taylor polynomial, not libm. Taylor steps: order P plus remainder on a Picard-checked box.
// Build: g++ -O2 -ffp-contract=off -o edge_enclosure edge_enclosure.cpp
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
using namespace std;
static inline double dn(double a){return nextafter(a,-INFINITY);} static inline double up(double a){return nextafter(a,INFINITY);}
struct I{double l,h;I(double a=0):l(a),h(a){}I(double a,double b):l(a),h(b){}};
static inline I operator+(I a,I b){return I(dn(a.l+b.l),up(a.h+b.h));}
static inline I operator-(I a,I b){return I(dn(a.l-b.h),up(a.h-b.l));}
static inline I operator-(I a){return I(-a.h,-a.l);}
static inline I operator*(I a,I b){double p=a.l*b.l,q=a.l*b.h,r=a.h*b.l,s=a.h*b.h;return I(dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s))));}
static I divp(I a,double d){return I(dn(a.l/d),up(a.h/d));} // d>0
static I rat(double n,double d){return I(dn(n/d),up(n/d));}
static I hull(I a,I b){return I(min(a.l,b.l),max(a.h,b.h));}
static bool sub(I a,I b){return a.l>=b.l&&a.h<=b.h;}
static I meet(I a,I b){I c(max(a.l,b.l),min(a.h,b.h));if(!(c.l<=c.h)){puts("EMPTY MEET");exit(2);}return c;}
static bool bad=false; // set when an exponent leaves the range; the step then fails and proves nothing
static I exp1(double x){ if(!(fabs(x)<30)){bad=true;return I(1);} double r=x/1024; I s(1),t(1);
  for(int k=1;k<=10;k++){t=divp(t*I(r),k);s=s+t;} s=s+I(-1e-23,1e-23); // |r|<.0293: tail < 2*.0293^11/11! < 1e-23
  for(int k=0;k<10;k++)s=s*s; return s;}
static I iexp(I x){return I(exp1(x.l).l,exp1(x.h).h);}
const int P=10;
struct Par{I r1,r2,g1,g2,a1,a2,b1,b2,x0,y0;double T;}; Par q;
struct V{I x,y,zx,zy;};
// time derivative coefficients. mode gap: scale=1; window: scale=l, D and dD given, s = local variable in [0,1] as series s0+t
struct Src{bool on;I D,dD,sc;};
static void series(const V&v,I s0,const Src&S,V*c,int n){ // c[0..n]
  static thread_local I a[P+2],b[P+2],R[P+2],Q[P+2],da[P+2],db[P+2],dR[P+2],dQ[P+2],w[P+2],dw[P+2];
  c[0]=v;
  for(int k=0;k<n;k++){
    w[k]=c[k].y-c[k].x;
    if(k==0){a[0]=iexp(v.x);b[0]=iexp(v.y);R[0]=iexp(w[0]);Q[0]=iexp(-w[0]);}
    else{I A,B,C,D;for(int j=1;j<=k;j++){I J((double)j);A=A+J*c[j].x*a[k-j];B=B+J*c[j].y*b[k-j];C=C+J*w[j]*R[k-j];D=D-J*w[j]*Q[k-j];}
      a[k]=divp(A,k);b[k]=divp(B,k);R[k]=divp(C,k);Q[k]=divp(D,k);}
    dw[k]=c[k].zy-c[k].zx;
    I A,B,C,D;for(int j=0;j<=k;j++){A=A+a[j]*c[k-j].zx;B=B+b[j]*c[k-j].zy;C=C+R[j]*dw[k-j];D=D-Q[j]*dw[k-j];}
    da[k]=A;db[k]=B;dR[k]=C;dQ[k]=D;
    I n1=(k==0?I(1):I(0))-a[k]-b[k];
    I fx=q.r1*n1+q.g2*R[k],fy=q.r2*n1+q.g1*Q[k]; if(k==0){fx=fx-q.g1;fy=fy-q.g2;}
    I hx=q.g2*dR[k]-q.r1*(da[k]+db[k]),hy=q.g1*dQ[k]-q.r2*(da[k]+db[k]);
    fx=fx*S.sc;fy=fy*S.sc;hx=hx*S.sc;hy=hy*S.sc;
    if(S.on){ I two(2),four(4);
      if(k==0){fx=fx-S.D*(q.a1+two*q.b1*S.D*s0);fy=fy-S.D*(q.a2+two*q.b2*S.D*s0);
        hx=hx-S.dD*(q.a1+four*q.b1*S.D*s0);hy=hy-S.dD*(q.a2+four*q.b2*S.D*s0);}
      if(k==1){fx=fx-two*q.b1*S.D*S.D;fy=fy-two*q.b2*S.D*S.D;hx=hx-four*q.b1*S.D*S.dD;hy=hy-four*q.b2*S.D*S.dD;}}
    c[k+1].x=divp(fx,k+1);c[k+1].y=divp(fy,k+1);c[k+1].zx=divp(hx,k+1);c[k+1].zy=divp(hy,k+1);}
}
static bool step(V&v,I s0,double h,const Src&S){ bad=false;
  V c[P+2],d[P+2]; I H(0,h); series(v,s0,S,c,P);
  // Picard box: B with v+[0,h]F(B) inside B
  V B; auto infl=[&](I a,I f){I t=a+H*f*I(1.5);double e=1e-9+0.1*(t.h-t.l)+0.02*h*(fabs(f.l)+fabs(f.h));return hull(a,I(t.l-e,t.h+e));};
  B.x=infl(v.x,c[1].x);B.y=infl(v.y,c[1].y);B.zx=infl(v.zx,c[1].zx);B.zy=infl(v.zy,c[1].zy);
  I sb=s0+H; bool ok=false;
  for(int it=0;it<8&&!ok;it++){ series(B,sb,S,d,1);
    V N;N.x=v.x+H*d[1].x;N.y=v.y+H*d[1].y;N.zx=v.zx+H*d[1].zx;N.zy=v.zy+H*d[1].zy;
    ok=sub(N.x,B.x)&&sub(N.y,B.y)&&sub(N.zx,B.zx)&&sub(N.zy,B.zy);
    if(!ok){auto g=[&](I n,I b){I u=hull(n,b);double e=.2*(u.h-u.l);return I(u.l-e,u.h+e);};B.x=g(N.x,B.x);B.y=g(N.y,B.y);B.zx=g(N.zx,B.zx);B.zy=g(N.zy,B.zy);} }
  if(!ok||bad)return false;
  series(B,sb,S,d,P+1); // coefficient P+1 over the box = Lagrange remainder
  V r=d[P+1]; I hh(h); for(int k=P;k>=0;k--){r.x=r.x*hh+c[k].x;r.y=r.y*hh+c[k].y;r.zx=r.zx*hh+c[k].zx;r.zy=r.zy*hh+c[k].zy;}
  if(bad)return false; v=r;return true;}
// one cell; returns false if the step fails. out: enclosures of n1(T),n2(T)

static bool cell(I D1c,I D2c,I D1,I D2,double d1,double d2,double w,I&n1,I&n2){
  V m;m.x=q.x0;m.y=q.y0; V b=m; I W(-w,w); // m: midpoint trajectory, z unused; b: cell box
  Src s1c{true,D1c,I(0),rat(1,50)},s2c{true,D2c,I(0),rat(1,50)},s1{true,D1,I(d1),rat(1,50)},s2{true,D2,I(d2),rat(1,50)},g{false,I(0),I(0),I(1)};
  auto both=[&](I s0,double h,const Src&A,const Src&B)->bool{
    m.zx=I(0);m.zy=I(0); if(!step(m,s0,h,A))return false; m.zx=I(0);m.zy=I(0);
    if(w==0){b=m;return true;}
    if(!step(b,s0,h,B))return false;
    b.x=meet(b.x,m.x+W*b.zx);b.y=meet(b.y,m.y+W*b.zy);
    if(b.zx.h-b.zx.l>1e3||b.zy.h-b.zy.l>1e3||b.x.h-b.x.l>6||b.y.h-b.y.l>6)return false;return true;};
  const int nw=NW;
  for(int i=0;i<nw;i++)if(!both(I(i/(double)nw),1.0/nw,s1c,s1))return false;
  // gap of length 1-l: unit time with the field scaled by 1-l=49/50, 16 steps
  {Src gg=g;gg.sc=rat(49,50);for(double t=0,h=1.0/NG;t<1;t+=h){while(h<1.0/16&&t>=NQ*h&&fmod(t,2*h)==0)h*=2;if(!both(I(0),h,gg,gg))return false;}}
  for(int i=0;i<nw;i++)if(!both(I(i/(double)nw),1.0/nw,s2c,s2))return false;
  {Src gg=g;gg.sc=rat(49,50);for(double t=0,h=1.0/NG;t<1;t+=h){while(h<1.0/16&&t>=NQ*h&&fmod(t,2*h)==0)h*=2;if(!both(I(0),h,gg,gg))return false;}}
  for(int i=0;i<(int)(16*(q.T-2));i++)if(!both(I(0),1.0/16,g,g))return false;
  bad=false;n1=iexp(b.x);n2=iexp(b.y);return !bad;}
int main(int argc,char**argv){
  // argv: r1 r2 g1 g2 a1 a2 b1 b2 (integers in units of 1e-5), n1(0) numerator/denominator, n2(0) num, T, D1*1000, D2*1000, p1, p2 (integers), 1e7*target bound; the source range T>=2 must be a multiple of 1/16
  if(argc<18){puts("usage");return 1;} double v[18];for(int i=1;i<18;i++)v[i]=atof(argv[i]);
  I*pp[8]={&q.r1,&q.r2,&q.g1,&q.g2,&q.a1,&q.a2,&q.b1,&q.b2};for(int i=0;i<8;i++)*pp[i]=rat(v[i+1],1e5);
  // logarithm of the initial values: bisect with the interval exponential
  auto lnr=[&](double n,double d){I t=rat(n,d);double a=-25,b=1;for(int i=0;i<200;i++){double c=(a+b)/2;if(iexp(I(c)).h<t.l)a=c;else break;}
    double lo=-25,hi=1;for(int i=0;i<200;i++){double c=(lo+hi)/2;if(exp1(c).h<=t.l)lo=c;else hi=c;} double lo2=-25,hi2=1;for(int i=0;i<200;i++){double c=(lo2+hi2)/2;if(exp1(c).l>=t.h)hi2=c;else lo2=c;} return I(lo,hi2);};
  q.x0=lnr(v[9],v[10]);q.y0=lnr(v[11],v[10]);q.T=v[12]; I p1(v[15]),p2(v[16]); double target=v[17]; // v[17]*1e-7 = lower bound to certify on each edge
  target/=1e7; I n1,n2; I A=rat(v[13],1000),B=rat(v[14],1000);
  if(!cell(A,B,A,B,0,0,0,n1,n2)){puts("point failed");return 2;} I e=p1*n1+p2*n2;
  printf("e at (%g,%g) in [%.12f,%.12f]; n1 in [%.10f,%.10f], n2 in [%.10f,%.10f]\n",v[13]/1000,v[14]/1000,e.l,e.h,n1.l,n1.h,n2.l,n2.h);
  double worst=1e9;long cells=0;
  for(int ed=0;ed<3;ed++){ double mn=1e9;long c0=cells; vector<pair<double,double>>st; // cells as dyadic [u,u+len] of [0,3]
    for(int i=0;i<48;i++)st.push_back({i/16.0,1/16.0});
    while(!st.empty()){auto[u,len]=st.back();st.pop_back(); double w=len/2,c=u+w; // exact dyadic
      I U(u,u+len),Z(0),C(c); I D1c,D2c,D1,D2;double d1,d2;
      if(ed==0){D1c=D1=Z;D2c=C;D2=U;d1=0;d2=1;} else if(ed==1){D2c=D2=Z;D1c=C;D1=U;d1=1;d2=0;}
      else{D1c=C;D1=U;D2c=I(3-c);D2=I(3-u-len,3-u);d1=1;d2=-1;}
      bool ok=cell(D1c,D2c,D1,D2,d1,d2,w,n1,n2);cells++; double lo=ok?(p1*n1+p2*n2).l:-1;
      if(lo>target)mn=min(mn,lo); else{ if(len<1e-6){printf("edge %d FAILS near u=%.8f lo=%.8f\n",ed,u,lo);return 3;} st.push_back({u,w});st.push_back({c,w});}}
    printf("edge %s: e > %.10f on the whole edge (cells %ld)\n",ed==0?"D1=0":ed==1?"D2=0":"D1+D2=3",mn,cells-c0);worst=min(worst,mn);}
  printf("CERTIFIED: e(interior point) <= %.10f < %.10f <= e on the boundary: %s\n",e.h,worst,e.h<worst?"yes":"NO");
  return e.h<worst?0:4;}
