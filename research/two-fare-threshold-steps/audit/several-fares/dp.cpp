// Independent program: fixed-point (F*64 fractional bits) exact-regime Taylor integration of
// D_n' = Psi(D_n)-Psi(D_{n-1}), Psi(D)=sum lam_i (p_i-D)^+, D_0=p_1, D_n(0)=0, with event location at every D_n = p_j.
// usage: dp N r R k  lam_1*R..lam_k*R  P p_1*P..p_k*P  [dump times as multiples of 1/16 ...]   (step 2^-r)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <cmath>
#include <vector>
#include <string>
#include <algorithm>
typedef unsigned __int128 u128; typedef uint64_t u64; typedef int64_t i64;
#ifndef F
#define F 5
#endif
const int W=F+1;
struct X{u64 a[W];};
static X zero(){X x;memset(&x,0,sizeof x);return x;}
static bool neg(const X&x){return x.a[W-1]>>63;}
static X add(const X&x,const X&y){X z;u64 c=0;for(int i=0;i<W;i++){u128 s=(u128)x.a[i]+y.a[i]+c;z.a[i]=(u64)s;c=s>>64;}return z;}
static X ng(const X&x){X z;u64 c=1;for(int i=0;i<W;i++){u128 s=(u128)(~x.a[i])+c;z.a[i]=(u64)s;c=s>>64;}return z;}
static X sub(const X&x,const X&y){return add(x,ng(y));}
static X smul(const X&x,i64 m){bool n=neg(x)^(m<0);X y=neg(x)?ng(x):x;u64 mm=m<0?-m:m;u64 c=0;for(int i=0;i<W;i++){u128 s=(u128)y.a[i]*mm+c;y.a[i]=(u64)s;c=s>>64;}return n?ng(y):y;}
static X sdiv(const X&x,u64 m){bool n=neg(x);X y=n?ng(x):x;u128 r=0;for(int i=W-1;i>=0;i--){u128 s=(r<<64)|y.a[i];y.a[i]=(u64)(s/m);r=s%m;}return n?ng(y):y;}
static X mul(const X&x,const X&y){bool n=neg(x)^neg(y);X p=neg(x)?ng(x):x,q=neg(y)?ng(y):y;u64 t[2*W];memset(t,0,sizeof t);
 for(int i=0;i<W;i++){if(!p.a[i])continue;u64 c=0;for(int j=0;j<W;j++){u128 s=(u128)p.a[i]*q.a[j]+t[i+j]+c;t[i+j]=(u64)s;c=s>>64;}t[i+W]=c;}
 X z;for(int i=0;i<W;i++)z.a[i]=t[i+F];return n?ng(z):z;}
static double dbl(const X&x){bool n=neg(x);X y=n?ng(x):x;double r=0;for(int i=W-1;i>=0;i--)r+=ldexp((double)y.a[i],64*(i-F));return n?-r:r;}
static X fromd(double d){bool n=d<0;d=fabs(d);X z=zero();if(d==0)return z;int e;double m=frexp(d,&e);u64 M=(u64)ldexp(m,53);int sh=e-53+64*F; if(sh<0){M=sh>-64?M>>(-sh):0;sh=0;}int q=sh/64,b=sh%64;if(q<W)z.a[q]=M<<b;if(b&&q+1<W)z.a[q+1]=M>>(64-b);return n?ng(z):z;}
static X fromi(i64 v){X z=zero();z.a[F]=v;return z;}
static bool isz(const X&x){X y=neg(x)?ng(x):x;for(int i=1;i<W;i++)if(y.a[i])return false;return y.a[0]<64;}
static void pr(FILE*f,const X&x){X y=neg(x)?ng(x):x;fprintf(f,"%s%llu.",neg(x)?"-":"",(unsigned long long)y.a[F]);int nd=F*19;for(int i=0;i<nd;i++){y.a[F]=0;y=smul(y,10);fputc('0'+(int)y.a[F],f);}}
int main(int c,char**v){int q=1;int N=atoi(v[q++]),r=atoi(v[q++]);i64 R=atoll(v[q++]);int k=atoi(v[q++]);std::vector<i64>C(k+1,0);for(int i=1;i<=k;i++)C[i]=C[i-1]+atoll(v[q++]);
 std::vector<i64>lam(k+1);for(int i=1;i<=k;i++)lam[i]=C[i]-C[i-1];
 i64 P=atoll(v[q++]);std::vector<X>p(k+2,zero()),A(k+1,zero());for(int i=1;i<=k;i++){p[i]=sdiv(fromi(atoll(v[q++])),P);A[i]=add(A[i-1],smul(p[i],lam[i]));}
 std::vector<X>du;for(;q<c;q++)du.push_back(sdiv(fromi(atoll(v[q])),16));
 std::vector<X>D(N+1,zero());D[0]=p[1];std::vector<int>m(N+1,k);m[0]=1;std::vector<int>fr(k+1,1);
 X t=zero();std::vector<std::vector<X>>y;size_t dn=0;X one=fromi(1);double T2=ldexp(1.0,-r);
 auto ev=[&](int n,const X&s,int K){X z=y[K][n];for(int i=K-1;i>=0;i--)z=add(mul(z,s),y[i][n]);return z;};
 long steps=0;
 while(dn<du.size()||fr[2]<=N){steps++;
  y.assign(1,D);int K=0;for(;;){std::vector<X>z(N+1,zero());bool all=true;u64 dv=(u64)R*(K+1);
    for(int n=1;n<=N;n++){X w; if(K==0)w=add(sub(A[m[n]],A[m[n-1]]),sub(smul(y[0][n-1],C[m[n-1]]),smul(y[0][n],C[m[n]])));
      else w=sub(smul(y[K][n-1],C[m[n-1]]),smul(y[K][n],C[m[n]]));
      z[n]=sdiv(sdiv(w,dv),(u64)1<<r); if(!isz(z[n]))all=false;}
    y.push_back(z);K++; if(all||K>400)break;}
  X S=one;int ej=0;bool dump=false;
  if(dn<du.size()){X g=smul(sub(du[dn],t),(i64)1<<r);if(!neg(sub(S,g))){S=g;dump=true;}}
  for(int j=2;j<=k;j++)if(fr[j]<=N){int n=fr[j];X f1=sub(ev(n,S,K),p[j]);if(neg(f1))continue;
    X lo=zero(),hi=S,s=S;X f=f1;
    for(int it=0;it<400;it++){ if(neg(f))lo=s;else hi=s; 
      double sd=dbl(s),dd=0;for(int i=K;i>=1;i--)dd=dd*sd+i*dbl(y[i][n]);
      double st=-dbl(f)/dd; X ns=add(s,fromd(st)); bool bad=!(dd>0)||neg(sub(ns,lo))||neg(sub(hi,ns)); if(bad){ns=sdiv(add(lo,hi),2);}
      X df=sub(ns,s);s=ns;f=sub(ev(n,s,K),p[j]); if(isz(df)||isz(f))break; if(it==399)fprintf(stderr,"root slow j%d n%d\n",j,n);}
    if(!neg(sub(S,s))){S=s;ej=j;dump=false;}}
  bool full=!neg(sub(S,one));
  for(int n=1;n<=N;n++){if(full){X z=y[K][n];for(int i=K-1;i>=0;i--)z=add(z,y[i][n]);D[n]=z;}else D[n]=ev(n,S,K);}
  X dt=S;for(int i=0;i<r;i++)dt=sdiv(dt,2);t=add(t,dt);
  if(ej){int n=fr[ej];if(m[n]!=ej){fprintf(stderr,"mode order broken j%d n%d m%d\n",ej,n,m[n]);return 2;}D[n]=p[ej];m[n]=ej-1;fr[ej]++;printf("T %d %d ",ej,n);pr(stdout,t);puts("");}
  if(dump){for(int n=0;n<=N;n++){printf("D %.10g %d ",dbl(t),n);pr(stdout,D[n]);puts("");}dn++;}
 }
 fprintf(stderr,"steps %ld t=%g\n",steps,dbl(t));}
