// Referee's own certified cover. Double intervals, every operation widened by nextafter (IEEE sqrt,+,-,*,/ are correctly rounded).
// Params a=k*A, b=r+t(k-a-r). For each box: (i) H0<0 at u=a for the whole box, H0>0 for u>=Umax => a root exists for every parameter;
// (ii) branch and bound over u in [a,Umax]; every u-piece is discarded (no root), or shown stable-at-root, or unstable-at-root.
// All surviving pieces stable => STABLE. All unstable => EXCLUDED. else split.
#include <cstdio>
#include <cmath>
#include <algorithm>
#include <vector>
#include <cstdlib>
#include <cassert>
using namespace std;
struct I{double l,h;};
static inline double dn(double x){return nextafter(x,-INFINITY);} static inline double up(double x){return nextafter(x,INFINITY);}
static inline I mk(double x){return{x,x};}
static inline I operator+(I a,I b){return{dn(a.l+b.l),up(a.h+b.h)};}
static inline I operator-(I a,I b){return{dn(a.l-b.h),up(a.h-b.l)};}
static inline I operator*(I a,I b){double p=a.l*b.l,q=a.l*b.h,r=a.h*b.l,s=a.h*b.h;return{dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s)))};}
static inline I inv(I a){assert(a.l>0||a.h<0);return{dn(1/a.h),up(1/a.l)};}
static inline I operator/(I a,I b){return a*inv(b);}
static inline I sq(I a){double p=a.l*a.l,q=a.h*a.h;if(a.l>=0)return{max(0.0,dn(p)),up(q)};if(a.h<=0)return{max(0.0,dn(q)),up(p)};return{0,up(max(p,q))};}
static inline I rt(I a){assert(a.l>=0);return{max(0.0,dn(sqrt(a.l))),up(sqrt(a.h))};}
static inline I cube(I a){return a*sq(a);} // a>0
static inline I cap(I a,I b){I r{max(a.l,b.l),min(a.h,b.h)};assert(r.l<=r.h);return r;}
static inline double mid(I a){return .5*(a.l+a.h);}
const I one{1,1},two{2,2},four{4,4};
I K;
struct Par{I a,b,v,V,D,t,Q,w,Vq,m;bool mok;};
bool newton;
bool setup(I A,I t,Par&P){
  I a=K*A,r=rt(one+sq(a)),L=K-a;
  I b=(one-t)*r+t*L; // convex form
  {I b2=r+t*(L-r);b=cap(b,b2);}
  I c=a+b;{I c2=K-(one-t)*(L-r);c=cap(c,c2);}
  I j=rt(one+sq(c)),g=cube(r),h=cube(j);
  I den=h-cube(b); if(den.l<=0)return false; // h>b^3 always true; widen fails on huge boxes
  I v=a*sq(b)*(mk(8)-g)*h/(four*g*den); if(v.l<0)v.l=0;
  I V=(one-t)*sq(b)*c*g*(c+K)*(sq(j)+two*j+four)/(four*(j+two)*h*(sq(r)+r*b+sq(b))); if(V.l<0)V.l=0;
  I D=v*b/h-a/four; I W0=mk(.25)+v/h;
  P.a=a;P.b=b;P.v=v;P.V=V;P.t=t;
  if(newton){I den2=t*W0+V/g; if(den2.l<=0)return false; P.Q=t/den2;P.D=D;P.Vq=V/den2;} // Q=1/w , Vq=m/w
  else{ if(t.l<=0)return false; P.Q=one;P.D=mk(0);P.Vq=V/t;}
  return true;
}
// H0/w = u + Q(D-2p/s^3-v/e^2) - Vq/u^2
I force(const Par&P,I u){I p=u-P.a;I s=rt(one+sq(p));I e=P.b+u;
  I T=two*p/cube(s); 
  return u+P.Q*(P.D-T-P.v/sq(e))-P.Vq/sq(u);}
I forceMul(const Par&P,I u){I p=u-P.a;I s=rt(one+sq(p));I e=P.b+u;
  return cube(u)+P.Q*(P.D-two*p/cube(s)-P.v/sq(e))*sq(u)-P.Vq;}
// slope d/du of H0/w
I slope(const Par&P,I u){I p=u-P.a;I s=rt(one+sq(p));I e=P.b+u;I s5=cube(s)*sq(s);
  return one+P.Q*((four*sq(p)-two)/s5+two*P.v/cube(e))+two*P.Vq/cube(u);}
int kind(const Par&P,I u){ // 0 no root, 1 stable, 2 unstable, 3 unknown
  if(u.h<=0)return 0;
  I u1{max(u.l,1e-9),u.h};
  I f=forceMul(P,u1); if(f.l>0||f.h<0)return 0;
  I m=mk(mid(u1));{I ff=force(P,m)+slope(P,u1)*(u1-m); if(ff.l>0||ff.h<0)return 0;}
  I p=u1-P.a,s=rt(one+sq(p)),e=P.b+u1,s3=cube(s),s5=s3*sq(s);
  I Kk=(P.D+two*P.a/s3-P.v*P.b/cube(e))/u1;
  I QK=P.Q*Kk; I Bx=one-QK; I sg=mk(6)/s5-Kk; // X = Q*sg, sign X = sign sg
  I X=P.Q*sg; I Y=mk(3)+QK-X;   // Z=1+QK, Y=2+Z-X
  I C=X*Y, Dl=sq(Bx)-four*C;
  if(sg.h<0||Y.h<0||Bx.h<0||Dl.h<0)return 2;   // C<0 iff X,Y opposite sign given X+Y>0 or B<0
  if(sg.l>0&&Y.l>0&&Bx.l>0&&Dl.l>0)return 1;
  return 3;
}
int classify(const Par&P,int maxd){ // 1 stable,2 excluded,3 undecided
  // sign at u=a: only needed for existence
  double U=1; for(;;){I u=mk(U);I lo=u+P.Q*(P.D-mk(.7699)-P.v/sq(u))-P.Vq/sq(u);if(U>P.a.h&&lo.l>0)break;U*=2;if(U>1e6)return 3;}
  // for u>=U lo is increasing in u, and 2p/s^3<=0.76981 <= .7699
  bool ex; {I al{P.a.l,P.a.h}; if(P.a.l<=0){ex=true;} else {I f=sq(al)*(al+P.Q*P.D)-P.Vq; ex=f.h<0;} } // p=0; dropping -v/e^2<0
  // P.a.l==0: box touches a=0; actual a>0: a^2(a+QD)-Vq <0 checked by same formula
  if(P.a.l<=0){I al{0,P.a.h};I f=sq(al)*(al+P.Q*P.D)-P.Vq;ex=f.h<0;}
  vector<pair<I,int>> st; st.push_back({I{P.a.l,U},0}); bool s1=false,s2=false;int n=0;
  while(!st.empty()){auto [u,d]=st.back();st.pop_back();int k=kind(P,u);if(++n>6000)return 3;
    if(k==0)continue; if(k==1){s1=true;}else if(k==2)s2=true;else{ if(d>=maxd)return 3;double m=mid(u);st.push_back({{m,u.h},d+1});st.push_back({{u.l,m},d+1});continue;}
    }
  if(s2&&!s1)return 2; if(s1&&!s2)return ex?1:3; if(!s1&&!s2){if(ex){fprintf(stderr,"contradiction\n");abort();}return 2;} return 3;}
double arL[4],arU[4];long cnt[4];double tot_l=0,tot_u=0;FILE*out;
I weight(I A){I a=K*A;I x=K-a-rt(one+sq(a));if(x.l>=0)return x*K;if(x.h<=0)return (mk(0)-x)*K;I r{0,max(-x.l,x.h)};return r*K;}
// far-side merged widths: weight integral lower bound uses min over box
void rec(I A,I t,double wA,double wt){Par P;int r=3;
  if(setup(A,t,P))r=classify(P,20);
  double dA=A.h-A.l,dt=t.h-t.l;
  if(r==3){ double x=dA/wA,y=dt/wt; if(x>1||y>1){ if(x>=y){double m=mid(A);rec({A.l,m},t,wA,wt);rec({m,A.h},t,wA,wt);}else{double m=mid(t);rec(A,{t.l,m},wA,wt);rec(A,{m,t.h},wA,wt);}return;} }
  I ar=weight(A)*(mk(A.h)-mk(A.l))*(mk(t.h)-mk(t.l)); cnt[r]++;arL[r]=dn(arL[r]+max(0.0,ar.l));arU[r]=up(arU[r]+ar.h);
  if(r!=2)fprintf(out,"%d %.17g %.17g %.17g %.17g\n",r,A.l,A.h,t.l,t.h);
}
int main(int c,char**v){newton=v[1][0]=='N';double res=atof(v[2]);out=fopen(v[3],"w");
  double s=sqrt(3.0);K={dn(s),up(s)};
  int n=256;double t0=newton?0:1.0/16384; // P: t<1/16384 left undecided
  double tb=1.0/32;
  if(!newton){for(int i=0;i<n;i++){I A{i/(double)n,(i+1)/(double)n};I ar=weight(A)*mk(1.0/n)*mk(t0);cnt[3]++;arU[3]=up(arU[3]+ar.h);fprintf(out,"3 %.17g %.17g 0 %.17g\n",A.l,A.h,t0);}}
  for(int i=0;i<n;i++){I A{i/(double)n,(i+1)/(double)n};
    rec(A,{t0,tb},res,res/25);
    for(int j=1;j<32;j++)rec(A,{j*tb,(j+1)*tb},res,res);}
  for(int i=0;i<65536;i++){I A{i/65536.,(i+1)/65536.};I w=weight(A)*mk(1/65536.);tot_l=dn(tot_l+w.l);tot_u=up(tot_u+w.h);}
  printf("%s stable %ld excl %ld undec %ld\n",v[1],cnt[1],cnt[2],cnt[3]);
  printf("total area [%.9f,%.9f]\nstable area >= %.9f, <= %.9f (stable+undecided)\n",tot_l,tot_u,arL[1],up(arU[1]+arU[3]));
  printf("fraction [%.5f%%, %.5f%%]\n",100*arL[1]/tot_u,100*(arU[1]+arU[3])/tot_l);
}
