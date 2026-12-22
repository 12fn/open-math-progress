// AUDIT: independent rigorous branch and bound for inequality (2) of proof.md.
// Written from the proof text. Reads no certificate; uses outward-rounded doubles
// (nextafter after every operation), half-angle formulas, and unscaled derivatives.
// Usage: indep_bb [rlo rhi in 1e-4 units, optional mutation code]
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <algorithm>
#include <vector>
using namespace std;
static inline double dn(double x){return nextafter(x,-INFINITY);} static inline double up(double x){return nextafter(x,INFINITY);}
struct I{double l,h;I(double a=0):l(a),h(a){}I(double a,double b):l(a),h(b){}};
I operator+(I a,I b){return{dn(a.l+b.l),up(a.h+b.h)};} I operator-(I a,I b){return{dn(a.l-b.h),up(a.h-b.l)};}
I operator-(I a){return{-a.h,-a.l};}
I operator*(I a,I b){double p=a.l*b.l,q=a.l*b.h,r=a.h*b.l,s=a.h*b.h;return{dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s)))};}
I operator/(I a,I b){if(!(b.l>0)){puts("div");exit(2);}double p=a.l/b.l,q=a.l/b.h,r=a.h/b.l,s=a.h/b.h;return{dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s)))};}
I sqr(I a){double p=a.l*a.l,q=a.h*a.h;if(a.l<=0&&a.h>=0)return{0,up(max(p,q))};return{max(0.,dn(min(p,q))),up(max(p,q))};}
I rt(I a){return{a.l<=0?0:max(0.,dn(sqrt(a.l))),up(sqrt(max(0.,a.h)))};}
I dec(double num,double den=10000){return I(num)/I(den);}
const I PI(3.141592653589793,3.1415926535897936); I DD;
// angle opposite a : sin^2(t/2) = (a+b-c)(a-b+c)/(4bc)
I ang(I a,I b,I c){I q=((a+b-c)*(a-b+c))/(4*b*c);double lo=max(0.,q.l),hi=min(1.,max(0.,q.h));
  double x=dn(2*asin(dn(sqrt(lo)))),y=up(2*asin(min(1.,up(sqrt(hi))))); return{max(0.,x-4e-15),y+4e-15};}
struct Row{I m,cap,g;};
vector<Row> inc[3],de[3]; I Hh[3],Wh[3]; int mut=0;
void setup(const int*t){I P=dec(t[2]),M=dec(t[3]),N=dec(t[4]),Z=dec(t[6]),B=dec(t[7]),C=dec(t[8]);
 for(int i=0;i<3;i++)inc[i].clear(),de[i].clear(); I big(100);
 inc[0]={{dec(22,100),dec(47,1000),0}}; de[0]={{dec(185,1000),dec(58,1000),0},{dec(5,100),big,0}};
 inc[1]={{P,dec(19,1000),0},{dec(42,1000),dec(31,1000),0}};
 de[1]={{M,dec(26,1000),0},{N,C,B},{dec(62,1000),dec(42,1000),0},{dec(25,1000),big,0}};
 inc[2]={{P,dec(19,1000),0}}; de[2]={{Z,big,0}};
 Hh[0]=dec(50,100);Hh[1]=dec(45,100);Hh[2]=dec(42,100);Wh[0]=dec(13,100);Wh[1]=dec(19,100);Wh[2]=dec(16,100);}
struct Box{I w[3];I r;}; int ty; long cnt[4]; double worst;
// 0 unresolved,1 empty,2 value,3 derivative
int test(const Box&X){
 I r=X.r,R[3],L[3],a[3],q[3];int h[3];bool act=false,sm=true; double mg=0;
 for(int i=0;i<3;i++){R[i]=i<ty?r:I(1);h[i]=ty-(i<ty?1:0);}
 for(int i=0;i<3;i++){L[i]=R[(i+1)%3]+R[(i+2)%3];a[i]=L[i]+X.w[i];q[i]=sqr(a[i]);
  if(X.w[i].l>2*r.h)return 1; mg=max(mg,X.w[i].l); if(X.w[i].h>Hh[h[i]].l)act=true;}
 I F=(a[0]+a[1]+a[2])*(a[0]+a[1]-a[2])*(a[1]+a[2]-a[0])*(a[2]+a[0]-a[1]); I T=rt(F);
 I s(mg/2,r.h);I edge=0;
 if(act)for(int i=0;i<3;i++){ if(X.w[i].h<=Hh[h[i]].l)continue; int j=(i+1)%3,k=(i+2)%3;
  I br=q[j]+q[k]-q[i];
  if(ty==1||ty==2){ // y^2+z^2-2x^2+2s(l-2x) = (y-x)(y+x+2s)+(z-x)(z+x+2s)
   if((j<ty)!=(i<ty))br=br+(R[j]-R[i])*(R[j]+R[i]+2*s); if((k<ty)!=(i<ty))br=br+(R[k]-R[i])*(R[k]+R[i]+2*s);
   if((j<ty)!=(k<ty))br=br+(R[j]-R[k])*(L[i]+2*s)*((q[j]-q[k])/q[i]);}
  I num=a[i]*br; // =2*T*D
  double c2=(sqr(L[i]+2*r)-q[i]).h; if(c2<0)return 1; double cap=up(rt(I(c2)).h/2);
  double lim=(2*T*I(cap)).h; if(num.l>lim||num.h<-lim)return 1;
  if(T.l<=0)return 0; // cannot bound
  double v=min(cap,(num/(2*T)).h); if(mut==1)v=cap; if(X.w[i].l<=Hh[h[i]].h)v=max(v,0.);
  edge=edge+Wh[h[i]]*I(v);}
 if(!act){ // monotonicity from the tight point: enlarge gaps to [0,w.h]
  I A[3],Q[3];for(int i=0;i<3;i++){A[i]=L[i]+I(0,X.w[i].h);Q[i]=sqr(A[i]);}
  I G=(A[0]+A[1]+A[2])*(A[0]+A[1]-A[2])*(A[1]+A[2]-A[0])*(A[2]+A[0]-A[1]);
  if(G.l>0){I TT=rt(G);bool ok=true; // divide everything by a_i, area S=T/4
   for(int i=0;i<3&&ok;i++){int j=(i+1)%3,k=(i+2)%3;I t[3]; // T*dtheta/a_i ; 
    t[i]=2; t[j]=(Q[k]-Q[j])/Q[i]-1; t[k]=(Q[j]-Q[k])/Q[i]-1;
    I g=DD*(Q[j]+Q[k]-Q[i]); 
    // uniform/mixed: use sum of t = 0, subtract the i-th radius
    for(int v=0;v<3;v++)if(v!=i)g=g-(sqr(R[v])-sqr(R[i]))*t[v];
    double ch=0;
    for(int v=0;v<ty;v++){double m=0;
     for(auto&w:inc[h[v]])m=max(m,(w.m*I(max(0.,t[v].h))).h);
     for(auto&w:de[h[v]]){I z=w.m*I(max(0.,-t[v].l)); if(i==2&&ty==2)z=z+w.g*(TT/A[i]); m=max(m,z.h);}
     ch=up(ch+m);}
    if(!((g/2).l>=ch))ok=false;}
   if(ok)return 3;}}
 if(T.l<=0)return 0;
 I E=DD*(T/4-rt((R[0]+R[1]+R[2])*R[0]*R[1]*R[2])); I ch=0;
 I dth[3];for(int i=0;i<3;i++){int j=(i+1)%3,k=(i+2)%3;if((ty==1&&i==0)||(ty==2)||(ty==3))dth[i]=ang(a[i],a[j],a[k])-ang(L[i],L[j],L[k]);}
 if(ty==1)E=E+(1-sqr(r))*dth[0]/2; if(ty==2)E=E-(1-sqr(r))*dth[2]/2;
 for(int i=0;i<ty;i++){double m=0;
  for(auto&w:inc[h[i]])m=max(m,min(w.cap.h,(w.m*I(max(0.,dth[i].h))).h));
  for(auto&w:de[h[i]]){I z=w.m*I(max(0.,-dth[i].l));if(ty==2)z=z+w.g*X.w[2];m=max(m,min(w.cap.h,z.h));}
  ch=ch+I(m);}
 return E.l>=(edge+ch).h?2:0;}
void rec(Box X,int d){int c=test(X);cnt[c]++;if(c)return;
 if(d>90){printf("STUCK type %d w %.9f %.9f %.9f r %.9f\n",ty,X.w[0].l,X.w[1].l,X.w[2].l,X.r.l);exit(1);}
 int b=0;double bw=-1;for(int i=0;i<4;i++){I z=i<3?X.w[i]:X.r;double w=(z.h-z.l)*(i==3?3:1);if(w>bw)bw=w,b=i;}
 I&z=b<3?X.w[b]:X.r;I o=z;double m=(o.l+o.h)/2;z=I(o.l,m);rec(X,d+1);z=I(m,o.h);rec(X,d+1);}
int main(int c,char**v){ if(c>1)mut=atoi(v[1]);
 DD=PI/rt(I(12));
 // copied from the table in proof.md: lo hi P M N K Z B C
 static int t[11][9]={{4532,4570,1141,1092,1030,7107,270,542,303},{4570,4610,1070,1142,1068,7007,270,561,299},{4610,4650,1003,1198,1110,6905,270,582,295},{4650,4690,943,1260,1156,6806,270,605,291},{4690,4730,888,1331,1206,6710,350,576,287},{4730,4770,839,1411,1263,6616,350,606,283},{4770,4810,794,1504,1327,6525,350,639,279},{4810,4850,752,1612,1399,6437,430,626,275},{4850,4880,714,1699,1454,6351,430,652,271},{4880,4900,687,1762,1493,6288,470,645,268},{4900,4917,670,1824,1531,6247,470,664,266}};
 for(auto&s:t){ if(mut==2)s[7]*=2; if(mut==3)s[2]*=2; if(mut==4)DD=PI/rt(I(12))-I(0.002); setup(s); if(mut==5)for(int i=0;i<3;i++)Wh[i]=0;
  for(ty=0;ty<4;ty++){for(long&x:cnt)x=0;Box X;for(int i=0;i<3;i++)X.w[i]=I(0,1);X.r=I(dec(s[0]).l,dec(s[1]).h);rec(X,0);
   printf("slab %d-%d type %d: splits %ld empty %ld value %ld deriv %ld OK\n",s[0],s[1],ty,cnt[0],cnt[1],cnt[2],cnt[3]);fflush(stdout);}}
 puts("ALL SLABS, ALL TYPES VERIFIED");}
