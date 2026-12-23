// Program A. Two-fare dynamic programme in gauge variables (see proof.md, section 2), Taylor steps, long double.
// Usage: gauge_dp l1 l2 p1 p2 N   -> lines: n T_n x_n=T_n-delta n, width, Qplus, Qminus (at T_n)
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
typedef long double R; using std::vector;
int main(int c,char**v){ if(c<6)return 2;
 R l1=atof(v[1]),l2=atof(v[2]),p1=atof(v[3]),p2=atof(v[4]); int N=atoi(v[5]);
 R L=l1+l2,a=l2/logl(L/l1),de=1/a,x=l1/a,y=L/a,d=p1-p2,q=p2; const int K=30;
 int M=N+ (int)(14*sqrtl((R)N))+80+(int)(45/logl(y));   // indices kept; far states decay like y^-n
 vector<R> f(M+1); f[0]=d; for(int n=1;n<=M;n++) f[n]=q*powl(y,-(R)n);
 vector<vector<R>> C(K+1,vector<R>(M+1));
 R t=0,h0=0.25L*de; int m=0; R Tp=0;            // indices 0..m: f=H (negative side); >m: f=P
 while(m<N){
  R E=expl(l2*(t-de*(m+1))); int lo=std::max(0,m-(int)(14*sqrtl((R)m))-60);
  vector<R> e(K+1); e[0]=E; for(int k=1;k<=K;k++) e[k]=e[k-1]*l2/k;
  for(int n=lo;n<=M;n++) C[0][n]=f[n];
  for(int k=0;k<K;k++){
   for(int n=lo;n<=M;n++){ R r;
    if(n==0) r=-(1-x)*a*C[k][0];
    else if(n==lo) r=0;                          // negligible far tail (relative size < 1e-20)
    else if(n==m+1){ R s=0; for(int i=0;i<=k;i++) s+=e[i]*C[k-i][m]; r=-a*(C[k][n]+s);}
    else r=a*(C[k][n-1]-C[k][n]);
    C[k+1][n]=r/(k+1);} }
  auto ev=[&](int n,R h){R s=0;for(int k=K;k>=0;k--)s=s*h+C[k][n];return s;};
  R h=h0; bool hit=false;
  if(ev(m+1,h)<=0){ R A=0,B=h; for(int i=0;i<90;i++){R z=(A+B)/2; if(ev(m+1,z)>0)A=z;else B=z;} h=(A+B)/2; hit=true;}
  for(int n=lo;n<=M;n++) f[n]=ev(n,h);
  for(int n=0;n<lo;n++) f[n]=0;
  t+=h;
  if(hit){ m++; f[m]=0; R Qp=0,Qm=0; for(int n=m+1;n<=M;n++)Qp+=(n-a*t)*f[n]; for(int n=lo;n<=m;n++)Qm+=(a*t-n)*f[n];
   printf("%d %.15Lf %.12Lf %.12Lf %.12Lf %.12Lf\n",m,t,t-de*m,t-Tp,Qp,Qm); Tp=t; }
 } }
