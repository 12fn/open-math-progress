// referee integrator: v=1-u, v'=-w|v(t-1)|^b, from (3.3) of arXiv:2508.07268. Taylor elements in long double (written for a machine where that is a 113-bit format),
// power by the Euler recurrence, mesh graded to 0,1 and frac(T).
#include <cfloat>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <cmath>
using namespace std; typedef long double Q; const int K=36;
struct Sol{ Q b,w; vector<Q> p; vector<vector<Q>> U; /*unit n: ne*(K+1)*/ vector<Q> end; Q T=-1;};
static vector<Q> mesh(int n,Q fr){ vector<Q> p; for(int i=0;i<=n;i++)p.push_back((Q)i/n);
 auto grade=[&](Q c){ p.push_back(c); for(Q d=(Q)1/n; d>1e-18L; d/=1.6L){ if(c+d<1)p.push_back(c+d); if(c-d>0)p.push_back(c-d);} };
 grade(0);grade(1); if(fr>0&&fr<1)grade(fr); sort(p.begin(),p.end()); vector<Q> r; for(Q x:p){ if(r.empty()||x-r.back()>1e-22L) r.push_back(x);} r.back()=1; 
 if(fr>0&&fr<1){ for(Q&x:r) if(fabsl(x-fr)<1e-21L) x=fr; } return r;}
static void powser(const Q*a,Q b,Q r,Q*f){ // a scaled coefs (powers of x/r)
 Q s=a[0]<0?-1:1, m=fabsl(a[0]); for(int k=0;k<=K;k++)f[k]=0; if(m==0)return; f[0]=powl(m,b); Q s1=0; for(int k=1;k<4;k++)s1+=fabsl(a[k]); if(s1>0.8L*m) return; 
 for(int k=1;k<=K;k++){ Q t=0; for(int j=1;j<=k;j++) t+=(b*j-(k-j))*a[j]*f[k-j]; f[k]=t/(k*a[0]); } (void)s;}
static Q evalu(const Sol&S,Q t){ if(t<=0)return 1; int n=(int)floorl(t); if(n>=(int)S.U.size()) n=S.U.size()-1; Q x=t-n; int e=upper_bound(S.p.begin(),S.p.end(),x)-S.p.begin()-1; int ne=S.p.size()-1; if(e<0)e=0; if(e>=ne)e=ne-1;
 Q c=(S.p[e]+S.p[e+1])/2,r=(S.p[e+1]-S.p[e])/2,y=(x-c)/r,s=0; const Q*a=&S.U[n][e*(K+1)]; for(int k=K;k>=0;k--)s=s*y+a[k]; return s;}
static Sol solve(Q b,Q w,int N,int n,Q fr,Q cap=1e8L){ Sol S;S.b=b;S.w=w;S.p=mesh(n,fr);int ne=S.p.size()-1; vector<Q> u(ne*(K+1),(Q)0);
 for(int e=0;e<ne;e++){Q c=(S.p[e]+S.p[e+1])/2,r=(S.p[e+1]-S.p[e])/2;u[e*(K+1)]=1-w*c;u[e*(K+1)+1]=-w*r;} S.U.push_back(u);S.end.push_back(1-w);
 for(int m=1;m<N;m++){ vector<Q> z(ne*(K+1)); Q v=S.end.back(); Q f[K+1]; for(int e=0;e<ne;e++){ Q r=(S.p[e+1]-S.p[e])/2; powser(&S.U.back()[e*(K+1)],b,r,f); Q mi=0,pl=0; for(int k=0;k<K;k++){Q g=f[k]*r/(k+1); pl+=g; mi+=(k%2?-g:g); z[e*(K+1)+k+1]=-w*g;} Q vc=v-w*mi; z[e*(K+1)]=vc; v=vc-w*pl; }
  S.U.push_back(z);S.end.push_back(v); if(fabsl(v)>cap)break; } return S;}
static void findT(Sol&S){ for(size_t m=0;m<S.end.size();m++) if(S.end[m]<=0){ Q lo=m,hi=m+1; for(int i=0;i<118;i++){Q c=(lo+hi)/2; if(evalu(S,c)>0)lo=c;else hi=c;} S.T=hi; return;} S.T=-1; }
static Sol full(Q b,Q w,int N,int n=24){ Sol S=solve(b,w,N,n,-1); findT(S); if(S.T>0){ Q fr=S.T-floorl(S.T); S=solve(b,w,N,n,fr); findT(S);} return S;}
// +1 overshoot, -1 safe (q<=1 on a window and e w v^{b-1}<1), 0 unknown
static int cls(Q b,Q w,int n=24){ Q p=0; Sol S; int N=4; for(;N<=64;N*=2){ S=solve(b,w,N,n,-1); for(int m=0;m<N;m++){ if(S.end[m]<=0)return 1; if(m>=1){ Q vp=S.end[m-1]; if(2.718281828459045235360287471352662498L*w*powl(vp,b-1)<1){ bool ok=true; for(int i=0;i<=40;i++){Q t=m+(Q)i/40; if(w*powl(evalu(S,t-1),b)/evalu(S,t)>1){ok=false;break;}} if(ok)return -1; } } } } return 0;}
static Q thr(Q b,int n=24){ Q lo=0.3L,hi=b/(b+1); while(hi-lo>3e-32L){ Q c=(lo+hi)/2; if(c<=lo||c>=hi)break; int r=cls(b,c,n); if(r==0){break;} if(r>0)hi=c;else lo=c;} return (lo+hi)/2;}
static const char* s(Q x,int d=30){ static char B[8][80]; static int i=0; i=(i+1)%8; snprintf(B[i],80,"%.*Lg",d,x); return B[i];}
