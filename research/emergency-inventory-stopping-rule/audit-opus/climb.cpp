// Hill-climbs the relative loss of a false stop when S2 is restricted to S2<=S1 (the case the paper derives in detail),
// usage: climb SEED SECONDS SMAX le|any mu nu h b Ko Ke co ce (lambda=1 fixed; start must be a hit). Box: ratios as in clip().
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

#include <ctime>
struct Out{D loss;int st,g;R a,b;};
Out ev(const D*p,int SM,bool le){ std::vector<R>F; for(int S=1;S<=SM;S++)F.push_back(FS(S,le?SM:2*SM,le,1,p[0],p[1],p[2],p[3],p[4],p[5],p[6],p[7]));
 int st=-1;for(int i=0;i+1<SM;i++)if(F[i+1].g-F[i].g>=1e-9){st=i;break;} if(st<0)return{-1};
 int g=std::min_element(F.begin(),F.end(),[](R x,R y){return x.g<y.g;})-F.begin(); return{(F[st].g/F[g].g-1)*100,st+1,g+1,F[st],F[g]};}
int main(int n,char**v){ std::mt19937_64 r(atoi(v[1])); D secs=atof(v[2]);int SM=atoi(v[3]);bool le=!strcmp(v[4],"le"); D p[8];for(int i=0;i<8;i++)p[i]=atof(v[5+i]);
 std::normal_distribution<D>G; Out B=ev(p,SM,le); time_t t0=time(0);
 while(time(0)-t0<secs){ D q[8]; D sc=std::exp(-6*std::uniform_real_distribution<D>(0,1)(r)); for(int i=0;i<8;i++) q[i]=p[i]*std::exp((r()%2)*sc*G(r));
  // box: 1/500<=mu,nu<=5, .01<=h<=5, b<=1000, Ko<=Ke<=20Ko, co<=ce<=10co
  bool ok=q[0]>.002&&q[0]<5&&q[1]>.002&&q[1]<5&&q[2]>.01&&q[2]<5&&q[3]<1000&&q[5]>=q[4]&&q[5]<=20*q[4]&&q[7]>=q[6]&&q[7]<=10*q[6]; if(!ok)continue;
  Out o=ev(q,SM,le); if(o.loss>B.loss&&o.g<SM-3){B=o;std::copy(q,q+8,p);} }
 printf("%.5f%% stop %d %.6f (%d,%d,%d) glob %d %.6f (%d,%d,%d) mu=%.4g nu=%.4g h=%.4g b=%.4g Ko=%.4g Ke=%.4g co=%.4g ce=%.4g\n",B.loss,B.st,B.a.g,B.a.s,B.a.t,B.a.T,B.g,B.b.g,B.b.s,B.b.t,B.b.T,p[0],p[1],p[2],p[3],p[4],p[5],p[6],p[7]); }
