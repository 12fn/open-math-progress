// Written by the AI referee. Proves 1 + max_q E1 + max_r E2 <= target on the box of dimension four, proof.md, section 6, in interval arithmetic with outward rounding.
// Box corners are dyadic and exact in double. An interval stores (-lower, upper) and every operation rounds up. Compile with -frounding-math -ffp-contract=off.
// p, lambda, target are fractions: interval_check pn pd ln ld tn td [N], for example 83 200 23 40 253 50. A box that cannot be covered ends in "stuck" and exit code 1.
#include <cstdio>
#include <cstdlib>
#include <cfenv>
#include <cmath>
#include <vector>
#include <algorithm>
using namespace std;typedef double D;
struct I{D m,h;I(D x=0):m(-x),h(x){}I(D a,D b,int):m(a),h(b){}}; // m = -lower
static inline D lo(I a){return -a.m;}
static inline I operator+(I a,I b){return I(a.m+b.m,a.h+b.h,0);}
static inline I operator-(I a){return I(a.h,a.m,0);}
static inline I operator-(I a,I b){return a+(-b);}
static inline I operator*(I a,I b){D al=-a.m,bl=-b.m; // lower = min of products, upper = max; all products rounded up, negated operands for the lower end
 D h=max(max(al*bl,al*b.h),max(a.h*bl,a.h*b.h)),m=max(max(a.m*bl,a.m*b.h),max((-a.h)*bl,(-a.h)*b.h));return I(m,h,0);}
static inline I operator/(I a,I b){if(!(-b.m>0)){fprintf(stderr,"divisor not positive\n");exit(3);}
 D bl=-b.m;D h=max(a.h/bl,a.h/b.h),m=max(a.m/bl,a.m/b.h);return I(m,h,0);}
static inline I mx(I a,I b){return I(min(a.m,b.m),max(a.h,b.h),0);}
static inline I mn(I a,I b){return I(max(a.m,b.m),min(a.h,b.h),0);}
I p,l,T;int N=16;
struct B{D b0,b1,a0,a1,y0,y1,z0,z1;};
// upper bound for max of w(s-pw), 0<=w<=al, s=e+p al; s^2/(4p) is valid for every s>0
static inline I peak(I al,I e){I s=e+p*al;if(s.h<=0)return I(0);if(lo(s)>=(I(2)*p*al).h)return al*e;s=mx(s,I(0));return s*s/(I(4)*p);}
static inline I par(I c,I m,I u,I v){I w=(c*m-p)/(I(2)*p*m);w=mn(v,mx(u,w));return (c-p*w)*(I(1)+m*w);}
static D bound(B x,int n){
 x.z1=min(x.z1,x.y1);x.y0=max(x.y0,x.z0);if(x.y0>x.y1||x.z0>x.z1)return -1;
 I b0(x.b0),b1(x.b1),a0(x.a0),a1(x.a1),y0(x.y0),y1(x.y1),z0(x.z0),z1(x.z1),one(1),zero(0);
 I f=one-l,c=one+p*a1,Ylo=one/y1-one,L=mx(zero,Ylo*a0),H=c/p,e1(0),n1=one-l*b0*z0;
 if(x.y0>0)H=mn(H,one/y0-one);
 if(H.h>=lo(L)){I h=(H-L)/I(n);for(int i=0;i<n;i++){I u=L+I(i)*h,v=L+I(i+1)*h;
   I t=b0;if(x.a0>0&&lo(v)>0)t=mx(t,one-one/a0+Ylo/v);t=mn(t,one);
   I G=I(.5)*(one+b0*b0*mx(zero,y1-z1)+(one-y1)*t*t);
   I s=a0;if(x.y0>=1)s=one;else if(x.y0>0)s=mx(s,mn(one,mx(zero,u)*y0/(one-y0)));
   e1=mx(e1,par(c,n1/(f+l*G*s),u,v)+n1/(f+l*G*a0)*peak(a1,one-p*u));}}
 I be=b1*z1,c2=one+p*be,hr=c2/p;if(x.a0>0)hr=mn(hr,one/a0-one+(one-b0)*y1);
 I G=one-a1/I(2),n2=one-l*a0,e2(0),h=hr/I(n),d=one-b0*a0,k=n2/(f+l*G*z0);
 for(int i=0;i<n;i++){I u=I(i)*h,v=I(i+1)*h,s=z0;if(lo(d)>0)s=mx(s,mn(one,mx(zero,u)*a0/d));
   e2=mx(e2,par(c2,n2/(f+l*G*s),u,v)+k*peak(be,one-p*u));}
 I r=one+e1+e2;if(!(r.h==r.h))exit(4);return r.h;}
int main(int c,char**v){fesetround(FE_UPWARD);volatile D x1=1,x3=3;I t=I(x1)/I(x3);if(!(t.h>-t.m)||t.h-(-t.m)>1e-16){printf("rounding mode not honoured\n");return 2;}
 auto q=[&](int i){return I(atof(v[i]))/I(atof(v[i+1]));};p=q(1);l=q(3);T=q(5);if(c>7)N=atoi(v[7]);D TT=lo(T);
 vector<B> st{{0,1,0,1,0,1,0,1}};long n=0,lf=0,inf=0;D side=1,top=0;
 while(!st.empty()){B x=st.back();st.pop_back();if(++n>4000000000L){printf("gave up\n");return 1;}
  D u=bound(x,8);if(u<0){inf++;continue;}if(u>TT)u=bound(x,N);if(u>TT&&u<TT+.05)u=min(u,bound(x,8*N));if(u<=TT){lf++;top=max(top,u);continue;}
  D*g=&x.b0;int k=0;D best=1e9,w=0;for(int i=0;i<4;i++)w=max(w,g[2*i+1]-g[2*i]);
  for(int i=0;i<4;i++){if(g[2*i+1]-g[2*i]<w/32)continue;D m=(g[2*i]+g[2*i+1])/2;B a=x,b=x;(&a.b0)[2*i+1]=m;(&b.b0)[2*i]=m;D ua=max(TT,bound(a,8)),ub=max(TT,bound(b,8)),s=max(ua,ub)*2+ua+ub-.02*(g[2*i+1]-g[2*i]);if(s<best)best=s,k=i;}
  D m=(g[2*k]+g[2*k+1])/2;side=min(side,m-g[2*k]);if(m-g[2*k]<1e-7){printf("stuck\n");return 1;}
  B a=x,b=x;(&a.b0)[2*k+1]=m;(&b.b0)[2*k]=m;st.push_back(a);st.push_back(b);}
 printf("COVERED (interval arithmetic) p %s/%s lambda %s/%s target %s/%s boxes %ld leaves %ld infeasible %ld largest leaf bound %.12f smallest side %g\n",v[1],v[2],v[3],v[4],v[5],v[6],n,lf,inf,top,side);}
