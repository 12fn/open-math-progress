// referee's own: fair-walk first passage by DP, then R_n(b)=sum f_t g_n(t,s_t) for many n. usage modes below
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <string>
#include <cstring>
#include <omp.h>
#include <algorithm>
using namespace std; typedef __int128 I;
static vector<double> LF;
static void initLF(long N){LF.assign(N+1,0);long double c=0;for(long i=1;i<=N;i++){c+=logl((long double)i);LF[i]=c;}}
struct FP{vector<double> f;vector<int> s;double drop;};
// boundary: least s, s=t mod 2, with s*q >= p*sqrt t  (strict=1: >)
static bool SQ=false;
static long bd(long t,long p,long q,int strict){long s=(long)floor((SQ?sqrt((double)p/q):(double)p/q)*sqrt((double)t))-4;if(s<0)s=0; if((s^t)&1)s++;
  while(true){I l=SQ?(I)s*s*q:(I)s*s*q*q,r=SQ?(I)p*t:(I)p*p*t; if(strict? l>r : l>=r) break; s+=2;} return s;}
static FP fp(long p,long q,long N,double K,int strict){FP R;R.f.assign(N+1,0);R.s.assign(N+1,0);R.drop=0;
  long W=(long)((K+2)*sqrt((double)N))+20; // offset
  long B=(long)((SQ?sqrt((double)p/q):(double)p/q)*sqrt((double)N))+20; vector<double> A(W+B+4,0.0),C(W+B+4,0.0); A[W]=1; long lo=0,hi=0;
  for(long t=1;t<=N;t++){ long u=bd(t,p,q,strict); long nlo=lo-1,nhi=hi+1; long cut=-(long)(K*sqrt((double)t))-6;
    double*a=&A[W],*c=&C[W]; c[nlo-1]=0; c[nhi+1]=0; if(nhi+2<B)c[nhi+2]=0;
    #pragma omp simd
    for(long i=0;i<=(nhi-nlo)/2;i++){long s=nlo+2*i;c[s]=0.5*(a[s-1]+a[s+1]);}
    if(nhi>=u){ if(nhi>u){fprintf(stderr,"two values! t=%ld\n",t);} R.f[t]=c[nhi]; c[nhi]=0; R.s[t]=nhi; nhi-=2; }
    if(nlo<cut){R.drop+=c[nlo];c[nlo]=0;nlo+=2;}
    // clear guard cells for next step
    c[nlo-1]=c[nlo-2]=0; c[nhi+1]=c[nhi+2]=0; 
    lo=nlo;hi=nhi; swap(A,C); if(hi<lo)break; }
  return R;}
static double risk(const FP&F,long n,int odd){long A=odd==0?n/2:(odd==1?(n+1)/2:(n-1)/2),D=n-A; double S=0;const double L2=log(2.0);
  double c0=-LF[n]+LF[A]+LF[D];
  for(long t=1;t<=n;t++){double f=F.f[t]; if(f==0)continue; long s=F.s[t],a=(t+s)/2,d=t-a; if(a>A||d>D)continue; S+=f*exp(t*L2+LF[n-t]-LF[A-a]-LF[D-d]+c0);} return S;}
static double Q(double z){return .5*erfc(z/sqrt(2.0));}
static double zinv(int w,double n,double b){ // w=0: F, 1: G
  if(w==0) return (b-1-0.075*log(n))/0.7; double c=0.25+0.7*log(log(n))-b; double d=.3025-.2*c; return d<0?-9:(-.55+sqrt(d))/.1;}
int main(int c,char**v){string m=v[1];
 if(m=="risk"){ // risk p q strict n1 n2...
  long p=atol(v[2]),q=atol(v[3]);int st=atoi(v[4]);long N=0;for(int i=5;i<c;i++)N=max(N,atol(v[i]));initLF(N+2);FP F=fp(p,q,N,14,st);
  double fr=0;for(double x:F.f)fr+=x; printf("fair(%ld)=%.12g drop %.3g\n",N,fr,F.drop);
  for(int i=5;i<c;i++){long n=atol(v[i]);printf("n=%ld risk=%.13g",n,risk(F,n,n&1)); if(n&1)printf("  minus: %.13g",risk(F,n,2)); puts("");}
 }
 if(m=="ends"){ // ends w alpha z(string) nlo nhi dir(0 first,1 last): recursion on one parity (parity of nlo)
  int w=atoi(v[2]);double al=atof(v[3]),z=atof(v[4]);long lo=atol(v[5]),hi=atol(v[6]);int dir=atoi(v[7]);initLF(hi+2);const long q=1000000000;
  auto G=[&](double n){return w==0?1+.075*log(n)+.7*z:.25+.7*log(log(n))+.55*z+.05*z*z;};long calls=0;double worst=0;
  struct Z{long a,b;};vector<Z> st;st.push_back({lo,hi}); long found=-1;
  while(!st.empty()){Z x=st.back();st.pop_back();calls++;
    if(x.a<x.b){long p=(long)floor(G(x.a)*q)-1;FP F=fp(p,q,x.b,10,0);double r=risk(F,x.b,x.b&1);if(r*(1+1e-9)<=al){if(r/al>worst)worst=r/al;continue;}
      long mid=x.a+((x.b-x.a)/4)*2; if(dir==0){st.push_back({mid+2,x.b});st.push_back({x.a,mid});}else{st.push_back({x.a,mid});st.push_back({mid+2,x.b});}}
    else{long p=(long)floor(G(x.a)*q)-1,pp=(long)ceil(G(x.a)*q)+1;FP F=fp(p,q,x.a,10,0);double r=risk(F,x.a,x.a&1);if(r*(1+1e-9)<=al){if(r/al>worst)worst=r/al;continue;}
      FP H=fp(pp,q,x.a,10,1);double r2=risk(H,x.a,x.a&1);printf("n=%ld F=%.9f risk>= %.9g risk> %.9g\n",x.a,G(x.a),r,r2);if(r2>al){found=x.a;break;}}}
  printf("alpha=%g dir=%d found=%ld calls=%ld largest passed ratio=%.7f\n",al,dir,found,calls,worst);
 }
 if(m=="jscan"){ // jscan w n1 n2 step file(P Q): failing (just below the jump) -> per n best ratio & largest failing alpha
  SQ=true;int w=atoi(v[2]);long n1=atol(v[3]),n2=atol(v[4]),st=atol(v[5]);vector<pair<long,long>>J;FILE*g=fopen(v[6],"r");long x,y;while(fscanf(g,"%ld %ld",&x,&y)==2)J.push_back({x,y});
  initLF(n2+2);size_t M=(n2-n1)/st+1;vector<double> mr(M,0),mb(M,0),ma(M,0),lr(M,0);vector<double> af(M,0);
  #pragma omp parallel for schedule(dynamic,1)
  for(size_t j=0;j<J.size();j++){double b=sqrt((double)J[j].first/J[j].second);if(zinv(w,n1,b)<0)continue;FP F=fp(J[j].first,J[j].second,n2,14,0);
   for(size_t i=0;i<M;i++){long n=n1+i*st;double z=zinv(w,n,b);if(z<0)continue;double r=risk(F,n,n&1),a=Q(z);
    #pragma omp critical
    {if(r/a>mr[i]){mr[i]=r/a;mb[i]=b;ma[i]=a;} if(r>a*(1+1e-9)&&a>af[i])af[i]=a;}}}
  for(size_t i=0;i<M;i++)printf("%ld maxratio=%.8f b=%.6f alpha=%.4g largestfail=%.7g\n",n1+(long)i*st,mr[i],mb[i],ma[i],af[i]);
 }
 if(m=="scan"){ // scan w q p0 p1 dp amin K n-list-file : lines n1 n2; per line a_fail, a_unres
  int w=atoi(v[2]);long q=atol(v[3]),p0=atol(v[4]),p1=atol(v[5]),dp=atol(v[6]);double amin=atof(v[7]),K=atof(v[8]);
  vector<pair<long,long>> L;FILE*g=fopen(v[9],"r");long x,y;long N=0;while(fscanf(g,"%ld %ld",&x,&y)==2){L.push_back({x,y});N=max(N,y);}
  initLF(N+2);size_t M=L.size();vector<double> af(M,0),au(M,0),mr(M,0),mru(M,0),mb(M,0);
  long J=(p1-p0)/dp+1;
  #pragma omp parallel for schedule(dynamic,1)
  for(long j=J-1;j>=0;j--){long p=p0+j*dp;double b=(double)p/q,b2=(double)(p+dp)/q;
   // which n need this b
   bool any=false;long Nn=0;for(size_t i=0;i<M;i++){double z2=zinv(w,L[i].first,b2),z=zinv(w,L[i].second,b);if(z2>=0&&Q(z>0?z:0)>=amin){any=true;Nn=max(Nn,L[i].second);}}
   if(!any)continue; FP F=fp(p,q,Nn,K,0);
   for(size_t i=0;i<M;i++){double z1=zinv(w,L[i].first,b2),z0=zinv(w,L[i].second,b);if(z1<0)continue;double a0=Q(z0>0?z0:0),a1=Q(z1);if(a0<amin)continue;
     double r=risk(F,L[i].second,L[i].second&1); double r1=L[i].first==L[i].second?r:risk(F,L[i].first,L[i].first&1);
     // failing at b for n1 (block of one): r1>alpha(n1,b)
     double zz=zinv(w,L[i].first,b);double aa=zz<0?9:Q(zz);
     #pragma omp critical
     { if(zz>=0&&r1>aa*(1+1e-9)&&aa>af[i])af[i]=aa; if(r*(1+1e-9)>a1&&a0>au[i])au[i]=a0; if(zz>=0&&r1/aa>mr[i]){mr[i]=r1/aa;mb[i]=b;} if(r/a1>mru[i])mru[i]=r/a1; } } }
  for(size_t i=0;i<M;i++)printf("%ld %ld afail=%.7g aunres=%.7g maxratio=%.6f at b=%.5f upratio=%.6f\n",L[i].first,L[i].second,af[i],au[i],mr[i],mb[i],mru[i]);
 }
}
