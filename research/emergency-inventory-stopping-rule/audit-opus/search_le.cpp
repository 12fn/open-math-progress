// Random search for false stops when S2 is restricted to S2<=S1 (the case the paper derives in detail),
// usage: search_le SEED N SMAX [le|any] . Doubles; hits are re-checked exactly elsewhere.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <random>
#include <algorithm>
#include <cmath>
typedef double D; struct A{D a,b,c;}; static A f[400],N[400];
struct R{D g;int s,t,T;};
R FS(int S,int L,bool le,D lam,D mu,D nu,D h,D b,D Ko,D Ke,D co,D ce){ R B{1e300,0,0,0}; int M=le?S:L;
 for(int s=0;s<S;s++) for(int t=s;t<=M;t++){
  for(int i=0;i<=M;i++){ A r; if(!i) r={lam*b,-1,0}; else r={h*i+lam*f[i-1].a,-1+lam*f[i-1].b,lam*f[i-1].c};
   D den=i?lam+nu:nu; if(i<=s){r.a+=nu*(Ko+co*(S-i)); f[i]={r.a/den,r.b/den,r.c/den};continue;}
   A q={h*i,-1,0}; if(i==s+1)q.a+=lam*(Ko+co*(S-s)); else{q.a+=lam*N[i-1].a;q.b+=lam*N[i-1].b;q.c+=lam*N[i-1].c;}
   D w=lam+mu; if(i<=t){q.a-=mu*ce*i;q.c+=mu;N[i]={q.a/w,q.b/w,q.c/w};f[i]={(r.a+nu*N[i].a)/den,(r.b+nu*N[i].b)/den,(r.c+nu*N[i].c)/den};}
   else{D d=den-mu*nu/w; f[i]={(r.a+nu*q.a/w)/d,(r.b+nu*q.b/w)/d,(r.c+nu*q.c/w)/d};N[i]={(q.a+mu*f[i].a)/w,(q.b+mu*f[i].b)/w,(q.c+mu*f[i].c)/w};}}
  if(t==s){D g=-N[S].a/N[S].b;if(g<B.g)B={g,s,t,t};continue;}
  for(int T=t;T<=M;T++){D a1=N[S].a,b1=N[S].b,c1=N[S].c,a2=f[T].a+Ke+ce*T,b2=f[T].b,c2=f[T].c-1;D g=-(a1*c2-a2*c1)/(b1*c2-b2*c1);if(g<B.g)B={g,s,t,T};}}
 return B;}
int main(int n,char**v){ std::mt19937_64 r(atoi(v[1])); int K=atoi(v[2]),SM=atoi(v[3]); bool le=n<5||!strcmp(v[4],"le");
 auto U=[&](D a,D b){return std::uniform_real_distribution<D>(a,b)(r);}; auto Lg=[&](D a,D b){return std::exp(U(std::log(a),std::log(b)));};
 for(int k=0;k<K;k++){ D lam=1,mu=Lg(.005,3),nu=Lg(.02,3),h=Lg(.02,3),b=Lg(3,300),Ko=Lg(.05,60),Ke=Ko*Lg(1,20),co=U(0,3),ce=co+(U(0,1)<.3?0:Lg(.05,15));
  // round to 2 significant digits so hits are easy to restate
  auto q=[](D x){ if(x<=0)return 0.; D p=std::pow(10,std::floor(std::log10(x))-1); return std::round(x/p)*p;};
  mu=q(mu);nu=q(nu);h=q(h);b=q(b);Ko=q(Ko);Ke=q(Ke);co=q(co);ce=std::max(co,q(ce));
  std::vector<R> F; for(int S=1;S<=SM;S++){F.push_back(FS(S,2*SM,le,lam,mu,nu,h,b,Ko,Ke,co,ce));}
  int st=-1; for(int i=0;i+1<SM;i++) if(F[i+1].g-F[i].g>=1e-9){st=i;break;} if(st<0)continue;
  int g=std::min_element(F.begin(),F.end(),[](R x,R y){return x.g<y.g;})-F.begin();
  if(F[g].g<F[st].g-1e-8) printf("%.6f%% stop %d %.6f (%d,%d,%d) glob %d %.6f (%d,%d,%d) mu=%g nu=%g h=%g b=%g Ko=%g Ke=%g co=%g ce=%g\n",(F[st].g/F[g].g-1)*100,st+1,F[st].g,F[st].s,F[st].t,F[st].T,g+1,F[g].g,F[g].s,F[g].t,F[g].T,mu,nu,h,b,Ko,Ke,co,ce),fflush(stdout);
 }}
