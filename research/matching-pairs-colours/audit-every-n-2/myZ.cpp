// Own certificate for Section 6: Z(m,x)>0. Own interval class (nearest rounding, then outward by >=1 ulp), no libm but sqrt.
// blocks [m1,m2] of m (ratio 1.005; length 1 for m<100). c-window: for every m in the block X-Y(x,1/m) <= X(c_hi)-Y(c_lo/sqrt(m2)/(1+..), 1/m1) < d_{m1} off the window
// (Y increases in x and decreases in beta). Neither Lemma 4 nor U1 is used.
// tail: |Phi_k| <= 8 E(1-w_k)^k, and E(1-w_k)^k does not increase with k.   usage: myZ m1 m2 [fault]
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
using namespace std; typedef double R; static const R U=0x1p-52, T=1e-310;
static inline R up(R a){return a+fabs(a)*U+T;} static inline R dn(R a){return a-fabs(a)*U-T;}
struct I{R a,b;I(R x=0):a(x),b(x){} I(R x,R y):a(x),b(y){}};
static inline I operator+(I x,I y){return I(dn(x.a+y.a),up(x.b+y.b));}
static inline I operator-(I x,I y){return I(dn(x.a-y.b),up(x.b-y.a));}
static inline I operator*(I x,I y){R p=x.a*y.a,q=x.a*y.b,r=x.b*y.a,s=x.b*y.b;return I(dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s))));}
static inline I pm(I x,I y){return I(max(0.0,dn(x.a*y.a)),up(x.b*y.b));} // both >=0
static inline I inv(I x){if(!(x.a>0)){puts("inv");exit(3);}return I(dn(1/x.b),up(1/x.a));}
static inline I po(I x){return I(max(0.0,x.a),max(0.0,x.b));}
static I pw(I x,int k){I r(1);while(k){if(k&1)r=pm(r,x);k>>=1;if(k)x=pm(x,x);}return r;}
static I rt(R n){R s=sqrt(n);return I(dn(s),up(s));}
int fault=0;
// lower bound of Y(x,beta) at a point x (Lemma S4 i)
R Ylo(R x,I be){I X(x),q=I(1)-X,b=po(I(1)-be),B(1),Q(1);R s=0;for(int k=0;k<40/x+3;k++){I u=pm(q,B),a=X+u;I t=pm(Q,po((I(1)+a)*pw(a,k)-(I(1)+u)*pw(u,k)));s=dn(s+t.a);B=pm(B,b);Q=pm(Q,q);if(Q.b<1e-14)break;}return dn(x*s);}
I Xc(R c){I s=I(c)*I(c);return s*inv(I(1)+s);} // X at the point c
struct Occ{ // law of the number of different colours among k draws from m
 int m,lo,hi;vector<I>P;I lost;Occ(int m,int K):m(m),lo(0),hi(0),P(min(m,K)+3),lost(0){P[0]=I(1);}
 void step(){int h=min(hi+1,m);I im=inv(I(m));for(int d=h;d>=lo;d--){I v(0);if(d<=hi)v=pm(P[d],pm(I(d),im));if(d>lo)v=v+pm(P[d-1],pm(I(m-d+1),im));P[d]=po(v);}hi=h;
  while(lo<hi&&P[lo].b<1e-19){lost=lost+P[lo];P[lo]=I(0);lo++;} while(hi>lo&&P[hi].b<1e-19){lost=lost+P[hi];P[hi]=I(0);hi--;}}};
// NB: after a cut at the top hi grows again by one per step; the mass that would have gone there is in lost.
R Dlow(int m,R x){I X(x),q=I(1)-X,u=q*inv(I(m));int K=min(40/x+4,1e9);Occ o(m,K);I Q(1),S(0);int k=0;R e=1;for(;k<K;k++){I t(0),z(0);for(int d=o.lo;d<=o.hi;d++){I w=pm(u,I(d)),A=po(I(1)-w),C=d==m?I(0):po(q-w);I E=pw(A,k);z=z+pm(o.P[d],E);t=t+pm(o.P[d],po(E*(I(1)+A)-pw(C,k)*(I(1)+C)));}
  t=t+pm(o.lost,I(0,2));e=(z+o.lost).b;S=S+pm(Q,t);Q=pm(Q,q);o.step();if(2*e*Q.b/x<1e-12){k++;break;}}
 I Y=pm(X,S+I(0,2)*I(0,e)*Q*inv(X));I c2=X*X*inv(X*X+q*q*inv(I(m)));return (c2-Y).a;}
// lower bound of Z over the box X
R Zlo(int m,I X){I q=I(1)-X,im=inv(I(m)),u=q*im;int K=45/X.a+4;Occ o(m,K);I Q(1);R S=0;
 static vector<I>a,b,c1,c2,s1,s2,L,Rr;int J=min(m,K)+2;a.assign(J+1,I(0));b=c1=c2=s1=s2=a;L.assign(J+1,I(1));Rr=L;
 for(int d=0;d<=min(J,m);d++){I w=q*(I(d)*im),v=d==m?I(0):q*(I(m-d)*im),wn=q*(I(d+1)*im);a[d]=po(I(1)-w);b[d]=v;c1[d]=w*(X-w)-v*u;c2[d]=w*(X+w)+v*u;s1[d]=v*wn;s2[d]=v*(X+wn);}
 int k=0;R e=1;
 for(;k<K;k++){I t=o.lost*I(-8,8),z(0);for(int d=o.lo;d<=o.hi;d++){I dL=d==m?I(0):L[d]-L[d+1],dR=d==m?I(0):Rr[d]-Rr[d+1];if(fault==1)dL=I(0);z=z+pm(o.P[d],L[d]);t=t+o.P[d]*(L[d]*c1[d]+s1[d]*dL+Rr[d]*c2[d]-s2[d]*dR);}
  e=(z+o.lost).b;S=dn(S+(I(k+1)*Q*t).a);Q=pm(Q,q);o.step();for(int d=o.lo;d<=min(J,o.hi+4);d++){L[d]=pw(a[d],k+1);Rr[d]=pw(b[d],k+1);}
  if(k%8==7){I tl=I(8)*I(e)*Q*(I(k+2)*inv(X)+inv(X*X));if(tl.b<1e-6){k++;break;}}}
 I tl=I(8)*I(min(e,1.0))*Q*(I(k+1)*inv(X)+inv(X*X));return (X*(I(S)-tl)).a;}
int main(int n,char**v){if(n<3||n>4){puts("usage: myZ m1 m2 [fault]");return 2;}int m1=atoi(v[1]),m2=atoi(v[2]);if(n>3)fault=atoi(v[3]);long boxes=0;R worst=9,wm=0;int bad=0,done=0;R cmin=9,cmax=0;
 for(int m=m1;m<=m2;){int e=m<100?m:min(m2,(int)(m*1.005));R cl=1.13,cr=2.35,d=0;
  {for(R c=1.3;c<1.72;c+=.03){R x=c/(c+sqrt((R)m));d=max(d,Dlow(m,x));}
   if(fault==2)d+=.004;
   // window in c at eps=1/sqrt(e); start [0.2,8]: X(.2)<.0385<d_2, c>=8: 4/64-1/65<.0472
   I ie=inv(rt(e));cl=8;cr=.2;struct B{R a,b;};vector<B>Q{{.2,8}};while(!Q.empty()){B z=Q.back();Q.pop_back();I s=I(z.a)*ie;R x=(s*inv(I(1)+s)).a;R h=Xc(z.b).b;if(h<d||up(h-Ylo(x,inv(I(m))))<d)continue;if(z.b-z.a<.004){cl=min(cl,z.a);cr=max(cr,z.b);continue;}R t=(z.a+z.b)/2;Q.push_back({z.a,t});Q.push_back({t,z.b});}
   if(!(cr>cl)){puts("empty window");return 2;}
  }
  cmin=min(cmin,cl);cmax=max(cmax,cr);
  for(int j=m;j<=e;j++){I r=inv(rt(j));struct B{R a,b;};vector<B>Q;int k0=3;for(int i=0;i<k0;i++)Q.push_back({cl+(cr-cl)*i/k0,i==k0-1?cr:cl+(cr-cl)*(i+1)/k0});int c=0;while(!Q.empty()){B z=Q.back();Q.pop_back();boxes++;if(++c>3000){bad++;printf("FAIL m=%d c=%g\n",j,z.a);break;}I s=I(z.a,z.b)*r;I X((I(z.a)*r*inv(I(1)+I(z.a)*r)).a,(I(z.b)*r*inv(I(1)+I(z.b)*r)).b);R y=Zlo(j,X);if(y>0){if(y*sqrt((R)j)<worst){worst=y*sqrt((R)j);wm=j;}continue;}R t=(z.a+z.b)/2;Q.push_back({z.a,t});Q.push_back({t,z.b});}done++;}
  m=e+1;}
 printf("%s m=%d..%d done %d of %d, c-windows in [%.3f,%.3f], boxes %ld, smallest accepted bound*sqrt(m) %.5f at m=%g\n",bad||done<1||done!=m2-m1+1?"FAIL":"OK",m1,m2,done,m2-m1+1,cmin,cmax,boxes,worst,wm);return bad||done<1||done!=m2-m1+1;}
