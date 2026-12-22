// Own enumerator for the zero-lead-time (s1,S1,s2,S2) CTMC. For each (s,S,t) one forward pass
// writes every relative value as a+b*g+c*z, z = f(T)+Ke+ce*T, so all T cost O(1) each.
// usage: enum lam mu nu h b Ko Ke co ce Lmax Smax mode   -> lines "S F s t T"
// mode: any = (P); le = S2<=S1 only; gt = S2>S1 only; t<=S = s2<=S1; s0 = s1=0 only; s1 = s1>=1;
//       strict = no zero-unit orders and no abstention class (t>s, T>t); lit = literal Table 2 ranges
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <cmath>
typedef long double D; struct A{D a,b,c;};
int main(int n,char**v){ D lam=atof(v[1]),mu=atof(v[2]),nu=atof(v[3]),h=atof(v[4]),b=atof(v[5]),Ko=atof(v[6]),Ke=atof(v[7]),co=atof(v[8]),ce=atof(v[9]);
 int L=atoi(v[10]),SM=atoi(v[11]); const char*m=v[12]; std::vector<A>f(L+1),N(L+1);
 for(int S=1;S<=SM;S++){ D best=1e300;int bs=0,bt=0,bT=0;
  for(int s=0;s<S;s++){ if(!strcmp(m,"s0")&&s)break; if(!strcmp(m,"s1")&&!s)continue;
   for(int t=s;t<=L;t++){ if(!strcmp(m,"t<=S")&&t>S)break; if(!strcmp(m,"strict")&&t==s)continue;
    for(int i=0;i<=L;i++){ A r;
     if(i==0) r={lam*b,-1,0}; else r={h*i+lam*f[i-1].a,-1+lam*f[i-1].b,lam*f[i-1].c};
     D den=i?lam+nu:nu;
     if(i<=s){ r.a+=nu*(Ko+co*(S-i)); f[i]={r.a/den,r.b/den,r.c/den}; continue;}
     A q={h*i,-1,0}; if(i==s+1) q.a+=lam*(Ko+co*(S-s)); else {q.a+=lam*N[i-1].a;q.b+=lam*N[i-1].b;q.c+=lam*N[i-1].c;}
     if(i<=t){ q.a-=mu*ce*i; q.c+=mu; N[i]={q.a/(lam+mu),q.b/(lam+mu),q.c/(lam+mu)};
       f[i]={(r.a+nu*N[i].a)/den,(r.b+nu*N[i].b)/den,(r.c+nu*N[i].c)/den}; }
     else { D det=1-mu*nu/((lam+mu)*den); // f=(r+nu N)/den ; N=(q+mu f)/(lam+mu)
       f[i].a=(r.a+nu*q.a/(lam+mu))/den/det; f[i].b=(r.b+nu*q.b/(lam+mu))/den/det; f[i].c=(r.c+nu*q.c/(lam+mu))/den/det;
       N[i].a=(q.a+mu*f[i].a)/(lam+mu);N[i].b=(q.b+mu*f[i].b)/(lam+mu);N[i].c=(q.c+mu*f[i].c)/(lam+mu);} }
    if(t==s){ D g=-N[S].a/N[S].b; if(g<best-1e-13L){best=g;bs=s;bt=t;bT=t;} continue; }
    for(int T=t;T<=L;T++){ if(!strcmp(m,"le")&&T>S)break; if(!strcmp(m,"gt")&&T<=S)continue; if(!strcmp(m,"strict")&&T==t)continue;
     D g;
     if(!strcmp(m,"lit")&&T>S){ g=h*T; }  // (T,F) is absorbing when no Table 2 row leaves it
     else{ // N[S]=0, f[T]+Ke+ce T = z
      D a1=N[S].a,b1=N[S].b,c1=N[S].c,a2=f[T].a+Ke+ce*T,b2=f[T].b,c2=f[T].c-1;
      g=-(a1*c2-a2*c1)/(b1*c2-b2*c1);}
     if(g<best-1e-13L){best=g;bs=s;bt=t;bT=T;} } } }
  if(best<1e299) printf("%d %.12Lf %d %d %d\n",S,best,bs,bt,bT); fflush(stdout);
 } }
