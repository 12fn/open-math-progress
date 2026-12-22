// Literal Table 2 ranges when S2>S1: (S2,F) has no exit, so those policies cost h*S2 and the best is h*(S1+1). Search for false stops then.
// usage: search_literal SEED N . Doubles; hits are re-checked exactly elsewhere.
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

int main(int n,char**v){ std::mt19937_64 r(atoi(v[1])); int K=atoi(v[2]); auto Lg=[&](D a,D b){D x=std::exp(std::uniform_real_distribution<D>(std::log(a),std::log(b))(r));D p=std::pow(10,std::floor(std::log10(x))-1);return std::round(x/p)*p;};
 for(int k=0;k<K;k++){ D mu=Lg(.02,5),nu=Lg(.02,5),b=Lg(.05,30),Ko=Lg(.1,20),Ke=Ko*3; std::vector<D>F; std::vector<R>q; for(int S=1;S<=14;S++){R x=FS(S,S,true,1,mu,nu,1,b,Ko,Ke,0,0);q.push_back(x);F.push_back(std::min(x.g,(D)(S+1)));}
  int st=0;while(st<13&&F[st+1]-F[st]<1e-9)st++; int g=std::min_element(F.begin(),F.end())-F.begin(); if(F[g]<F[st]-1e-6)printf("%.4f%% stop %d %.6f glob %d %.6f (%d,%d,%d) mu=%g nu=%g b=%g Ko=%g Ke=%g h=1 co=ce=0\n",(F[st]/F[g]-1)*100,st+1,F[st],g+1,F[g],q[g].s,q[g].t,q[g].T,mu,nu,b,Ko,Ke);}}
