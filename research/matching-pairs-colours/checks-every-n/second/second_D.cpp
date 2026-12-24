// Second, separately written interval certificate for Lemma D (shoes-every-n.md, Section 10), 1/50<=s<=1.
// Plain interval evaluation on small s-boxes, own interval class (outward rounding by nextafter). No derivative.
// For each N it uses the exact group sums in the form  P_k = x^2 sum_{l<=k} q^{k+l} + x^2 sum_{l<k} q^{k+l},
// W_k = the same sums weighted by the conditional means k(qk+xl), k(q(k-1)+xl)  (term by term, no closed form).
#include <cstdio>
#include <cmath>
#include <vector>
#include <algorithm>
using namespace std; const double INF=INFINITY;
struct I{double a,b;}; static double dn(double x){return nextafter(x,-INF);} static double up(double x){return nextafter(x,INF);}
I operator+(I x,I y){return{dn(x.a+y.a),up(x.b+y.b)};} I operator-(I x,I y){return{dn(x.a-y.b),up(x.b-y.a)};}
I operator*(I x,I y){double p=x.a*y.a,q=x.a*y.b,r=x.b*y.a,s=x.b*y.b;return{dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s)))};}
I operator/(I x,I y){ I z{dn(1/y.b),up(1/y.a)}; return x*z;} // y>0
I C(double v){return{v,v};} double wd(double x,int k,int d){while(k--)x=d<0?dn(x):up(x);return x;}
I Exp(I x){return{max(0.0,wd(exp(x.a),4,-1)),wd(exp(x.b),4,1)};} I Sq(double v){double r=sqrt(v);return{dn(r),up(r)};}
struct Box{I s,q,x;vector<I>F,W; vector<I>P;
 Box(double a,double b){s={a,b};q={dn(1/up(1+b)),up(1/dn(1+a))};x={dn(a/up(1+a)),up(b/dn(1+b))};}
 void grow(int K){while((int)F.size()<=K){int k=F.size(); if((int)P.size()<2*k+2){if(P.empty())P.push_back(C(1));while((int)P.size()<2*k+2)P.push_back({dn(P.back().a*q.a),up(P.back().b*q.b)});}
  I p=C(0),w=C(0); for(int l=0;l<=k;l++){I t=P[k+l];p=p+t;w=w+t*(C(k)*(q*C(k)+x*C(l)));if(l<k){p=p+t;w=w+t*(C(k)*(q*C(k-1)+x*C(l)));}}
  p=p*x*x;w=w*x*x; F.push_back(k?F[k-1]+p:p);W.push_back(k?W[k-1]+w:w);}}
 I phi(double a,double ea){I r=Sq(a);(void)ea;I e=Exp(C(0)-s*r);I u=C(1)-e;return{dn(max(0.0,u.a)*max(0.0,u.a)),up(u.b*u.b)};} };
// smallest sqrt(N) beyond which the tail inequality holds on the box
double edge(double a,double b){I s{a,b};double lo=1e9;{I T=C(.5)+(C(1)+C(a))/(C(2)+C(a));T=T-C(1)/(C(1)+C(a));T=T-(C(b)*C(b))/C(2);lo=T.a;}
 double t=1;while(true){I e=Exp(C(-t))*C(4)*C(1+t);if(e.b<=lo)break;t+=1./32;}return up(t/a);}
bool part1(double a,double b,int&Nm){Box B(a,b);double R=edge(a,b);Nm=(int)ceil(R*R)+1;I S=C(0);int K=1;
 for(int N=1;N<=Nm;N++){S=S+B.phi(N,0);bool g=false;for(int k=K;k<=K+3&&!g;k++){B.grow(k);I d=C(N)*B.F[k]-B.W[k]-S;if(d.a>0){g=true;K=k;}}if(!g)return false;}return true;}
bool part2(double a,double b,int&Mm){Box B(a,b);Mm=(int)ceil(edge(a,b))+1;auto ok=[&](int N,int K,I S){B.grow(K);return (C(N)*B.F[K]-B.W[K]-S).a>0;};
 I S=B.phi(1,0);if(!ok(1,1,S))return false;S=S+B.phi(2,0);if(!ok(2,1,S))return false;S=S+B.phi(3,0);if(!ok(3,1,S)||!ok(3,2,S))return false;
 for(int i=4;i<=6;i++)S=S+B.phi(i,0); if(!ok(6,2,S))return false;
 for(int M=3;M<=Mm;M++){if(!ok(M*(M-1),M,S))return false;S=S+C(2*M)*B.phi(M*(double)M+.5,0);if(!ok(M*(M+1),M,S))return false;}return true;}
int main(int c,char**){ if(c!=1){fputs("second_D takes no arguments\n",stderr);return 2;} for(int part=2;part>=1;part--){double a=part==1?0.3:0.0199,end=part==1?1.0:0.3000001,h=1e-3;long n=0;int mx=0;
  while(a<end){double b=min(a+h,end);int m=0;bool g=part==1?part1(a,b,m):part2(a,b,m);if(!g){h/=2;if(h<1e-9){printf("FAIL part %d s=%g\n",part,a);return 1;}continue;}n++;mx=max(mx,m);a=b;h*=1.3;}
  printf("OK part %d boxes %ld largest %s %d\n",part,n,part==1?"N":"M",mx);fflush(stdout);} puts("ALL OK"); return 0; }
