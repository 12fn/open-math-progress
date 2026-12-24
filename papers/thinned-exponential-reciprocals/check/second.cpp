// The second, older program for the certificates (Lemma 7 of the paper). It shares no code with cert.cpp and certify.py.
// All inequalities are checked with directed rounding (x87 long double, 64-bit mantissa). Build it as in second.sh:
// g++ -O2 -frounding-math on x86. GCC ignores the pragma FENV_ACCESS below, so -frounding-math is needed.
// It shows H_i >= 0 and G_i >= 0 only, that is 1/f >= 0. It does not compare G_i with 1/i!.
// The tail bound is a little larger than T in the paper. With x = 2 r lambda, each term x^(I+1-l)/(I+1-l)! * lambda^l |V_l| is
// replaced by its bound with l = D. This is allowed because lambda >= 1 and because x^k/k! decreases for k >= x.
// Coefficients are scaled by r^i, r = 9N/32.   dn(...) rounds down, up(...) rounds up.
#include <cfenv>
#include <cfloat>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
#pragma STDC FENV_ACCESS ON
static_assert(LDBL_MANT_DIG==64,"needs the 80-bit long double of x86");
typedef long double R; typedef std::vector<R> Vec;
static inline void DN(){fesetround(FE_DOWNWARD);} static inline void UP(){fesetround(FE_UPWARD);}
int cert(int N,bool verbose){
  const R r=(R)9*N/32;                         // exact
  const int Icap=16*N+60;
  Vec el(Icap+1),eu(Icap+1);                   // e_k = r^k/k!
  DN(); el[0]=1; for(int k=1;k<=Icap;k++) el[k]=el[k-1]*r/k;
  UP(); eu[0]=1; for(int k=1;k<=Icap;k++) eu[k]=eu[k-1]*r/k;
  Vec hl(Icap+1,0),hu(Icap+1,0);               // h_{N+j} = e_N e_j g(j), g(j)=1-sum_{l odd} j^{(l)} N!/(N+l)!
  for(int j=0;j+N<=Icap;j++){
    R sl=0,su=0,t; DN(); t=1; for(int l=1;l<=j;l++){t=t*(j-l+1)/(N+l); if(l&1) sl+=t; if(t<1e-60L) break;}
    // rest after a break is nonnegative, so sl stays a lower bound
    UP(); t=1; for(int l=1;l<=j;l++){t=t*(j-l+1)/(N+l); if(l&1) su+=t;}
    // volatile: keeps every operation between the two calls that set the rounding mode
    volatile R SL=sl,SU=su,gl,gu,x1,x2; DN(); x1=SU; gl=1-x1; UP(); x2=SL; gu=1-x2;
    volatile R z1,z2,ag;
    if(gl>=0){DN(); z1=el[N]*el[j]; z1=z1*gl; hl[N+j]=z1;} else {UP(); ag=-gl; z1=eu[N]*eu[j]; z1=z1*ag; hl[N+j]=-z1;}
    if(gu>=0){UP(); z2=eu[N]*eu[j]; z2=z2*gu; hu[N+j]=z2;} else {DN(); ag=-gu; z2=el[N]*el[j]; z2=z2*ag; hu[N+j]=-z2;}
  }
  // choice of V (any numbers are allowed here: only the checks below matter)
  int D; Vec V; R eps; int Q;
  fesetround(FE_TONEAREST);
  if(N<=40){ D=(7*N)/2+1; int LL=D+1; V.assign(D+1,0); Vec C(D+1,0); C[0]=1;
    for(int i=1;i<=D;i++){R a=0; for(int k=N;k<=i;k++) a+=hl[k]*C[i-k]; C[i]=a; V[i]=a*std::min((R)1,(R)(LL-i)/(LL-2*N));}
    V[0]=1; eps=0.3L; Q=5*N+4; }
  else { D=(18*N)/5; V.assign(D+1,0); V[0]=1; R tau=0.03L;
    for(int i=N;i<=D;i++){R a=hl[i]; for(int k=N;k<=i-N;k++) a+=hl[k]*hl[i-k]; if(i>=2*N) a-=tau*el[N]*el[N]*el[i-2*N]*powl(2,i-2*N); V[i]=a;}
    eps=0.5L; Q=5*N; }
  for(int i=1;i<2*N;i++) V[i]=(i>=N)?hl[i]:0;  // makes K_i>=0 for i<2N
  if(N<=40){volatile R u=hl[N]; DN(); volatile R u2=u*u; volatile R u3=hl[2*N]; u2=u2+u3; V[2*N]=u2;}  // the same for i=2N
  int I=(N<=40)?16*N+50:14*N;
  // K_i = -V_i + sum_{l} V_l h_{i-l}  (i>=1),  lower bound Kl
  Vec Kl(I+1,0),P(I+1,0);                      // P = lower bound of e^x V
  DN();
  for(int i=1;i<=I;i++){ R a=(i<=D)?-V[i]:0; int lo=std::max(0,i-Icap),hi=std::min(D,i-N);
    for(int l=lo;l<=hi;l++) if(V[l]!=0) a+= V[l]>=0? V[l]*hl[i-l] : (-V[l])*(-hu[i-l]);
    Kl[i]=a; }
  for(int i=0;i<=I;i++){ R a=0; for(int l=0;l<=std::min(D,i);l++) if(V[l]!=0) a+= V[l]>=0? V[l]*el[i-l] : V[l]*eu[i-l]; P[i]=a; }
  Vec q(I+1,0); DN(); for(int i=1;i<=Q;i++) if(Kl[i]>0) q[i]=(1-eps)*Kl[i];
  Vec H(I+1,0),G(I+1,0);
  int badH=0,badG=0,fh=0,fg=0;
  DN(); G[0]=P[0];
  for(int i=1;i<=I;i++){ R a=Kl[i]-q[i],b=P[i]; int hi=std::min(i,Q);
    for(int k=N;k<=hi;k++){a+=q[k]*H[i-k]; b+=q[k]*G[i-k];}
    if(a<0){badH++; if(!fh) fh=i; a=0;} if(b<0){badG++; if(!fg) fg=i; b=0;} H[i]=a; G[i]=b; }
  // tail: lambda with sum q_k lambda^k >= 2
  R lam=1; DN(); for(;;lam+=1.0L/64){ R s=0,z=1; for(int k=1;k<=Q;k++){z*=lam; s+=q[k]*z;} if(s>=2) break; if(lam>8) break; }
  R w=HUGE_VALL,z=1; int gaps=0; DN(); for(int i=1;i<=I;i++){ z*=lam; if(i>I-Q-1){ w=std::min(w,std::min(H[i],G[i])*z);} }
  UP(); R A=0; for(int l=0;l<=D;l++) A+=fabsl(V[l]);
  R T=A; for(int k=1;k<=D;k++) T*=lam; volatile R lm=lam; volatile R xx=2*r*lm; R x=xx; int I1=I+1; for(int k=1;k<=I1-D;k++) T=T*x/k;
  bool mono=(R)(I1-D)>=x;
  fesetround(FE_TONEAREST);
  bool ok=!badH&&!badG&&lam<=8&&mono&&w>0&&T<=w;
  if(verbose||!ok) printf("N=%d %s D=%d Q=%d I=%d badH=%d(first %d) badG=%d(first %d) lambda=%.4Lf window_min=%.3Le tail=%.3Le\n",N,ok?"OK":"FAIL",D,Q,I,badH,fh,badG,fg,lam,w,T);
  return ok;
}
int main(int c,char**v){if(c<3) return 2; int a=atoi(v[1]),b=atoi(v[2]);bool vb=c>3;int n=0,g=0;for(int N=a;N<=b;N+=2){n++;g+=cert(N,vb);} printf("N=%d..%d: %d of %d certified\n",a,b,g,n); return g==n?0:1;}
