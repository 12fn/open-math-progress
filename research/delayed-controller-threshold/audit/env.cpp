// referee: independent rigorous check of the [1,2] part of Theorem 7. Monotone step-function envelopes Lo<=v<=Hi on a grid
// (no Taylor series, no ball arithmetic); every operation padded for rounding. Then Lemma 6 on a unit window.
#include <cstdio>
#include <cmath>
#include <vector>
using namespace std;
int run(double b,double wl,double wh,int N,double&gap){ // returns -1 certified no overshoot, +1 certified overshoot, 0 unknown
 const double P=1+1e-13,M=1-1e-13,A=4e-16,h=1.0/N; vector<double> L(N+1),H(N+1),l(N+1),u(N+1);
 for(int i=0;i<=N;i++){ L[i]=1-wh*(double)i*h*P-A; H[i]=1-wl*(double)i*h*M+A; }
 bool first=true; double Lp=1,Hp=1; vector<double> PL(N+1,1.0),PH(N+1,1.0); // previous unit
 for(int n=1;n<80;n++){ // L,H on [n-1,n]
  if(H[N]<0)return 1; if(!(L[N]>0)){gap=H[N]-L[N];return 0;}
  if(2.7182818284591*wh*pow(PH[N]*1.0,b-1)*P<1 || false){ // PH[N]>=v(n-1)
   bool ok=true; for(int i=0;i<N&&ok;i++){ if(!(wh*pow(PH[i],b)*P<L[i+1]))ok=false; } if(ok)return -1; }
  l[0]=L[N];u[0]=H[N]; double a=pow(L[0],b),A1=pow(H[0],b);
  for(int i=0;i<N;i++){ double c=pow(L[i+1],b),C=pow(H[i+1],b); l[i+1]=l[i]-wh*h*A1*P-A; u[i+1]=u[i]-wl*h*c*M+A; A1=C; }
  PL=L;PH=H;L=l;H=u; }
 return 0;}
int main(){ int bad=0,mx=0; 
 auto cells=[&](double p,double q,int n,double c){ int cert=0; for(int i=0;i<n;i++){ double a=p+(q-p)*i/n,b=p+(q-p)*(i+1)/n; double w=b/(b+1)-c*pow(b+1,-(b+3)); double wl=w-1e-14,wh=w+1e-14;
   if(i==0&&p==1){ if(wh<0.36787944117144){cert++;continue;} }
   int r=0,N=4000; double g; while(N<=1024000&&(r=run(a,wl,wh,N,g))==0)N*=4; if(N>mx)mx=N; if(r==-1)cert++; else {bad++;printf("FAIL cell %g %g r=%d gap=%g\n",a,b,r,g);} } printf("[%g,%g] c=%g certified %d of %d, finest grid %d\n",p,q,c,cert,n,mx); fflush(stdout); };
 cells(1,1.5,400,2.2); cells(1.5,2,500,1.0);
 // sanity: overshoot is detected just above, e.g. b/(b+1), and w slightly above g(2)
 double g; printf("controls: b=2 w=.6635 -> %d ; w=.6625 -> %d ; b=1.5 w=.6 -> %d\n",run(2,.6635,.6635,256000,g),run(2,.6625,.6625,256000,g),run(1.5,.6,.6,256000,g)); return bad; }
