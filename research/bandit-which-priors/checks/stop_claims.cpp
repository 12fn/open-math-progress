// Theorem G: the claims of its induction (Mono: "own down", "rival up", "others up"; Cross; and the comparison of two first plays, "swap"),
// for phi(u) = u (kind 0), exp(lu) (1), -exp(-lu) (2), in random cases. Floating point, so this is a test and not a proof.
// First the program is compared with exact values from stop_examples.py. Then: independent arms, where no claim may fail; and exactly one good arm,
// a control where Mono and Cross must fail. A comparison with nan counts as a failure. The numbers of cases are fixed.
// usage: stop_claims [full]      (full: ten times as many cases)
#include <cstdio>
#include <cstring>
#include <cmath>
#include <random>
#include <algorithm>
using namespace std; typedef double D; int m,L,kind; D f[4],g[4],v[4],c[6],l;
#define CHECK(x) do{ if(!(x)){ printf("FAILED line %d: %s\n",__LINE__,#x); return 1;} }while(0)
D E(const D*z){D t=0;for(int K=0;K<(1<<m);K++){D q=c[__builtin_popcount(K)];for(int i=0;i<m;i++)if(K>>i&1)q*=z[i];t+=q;}return t;}
D V(D*z,int n);
D U(D*z,int i,int n){D k=z[i],s=0;for(int x=0;x<L;x++){z[i]=k*f[x]/g[x];D w=V(z,n);s+=g[x]*(kind==0?w+v[x]*E(z):kind==1?exp(l*v[x])*w:exp(-l*v[x])*w);}z[i]=k;return s;}
D V(D*z,int n){D e=E(z),b=kind==0?0:kind==1?e:-e;if(!n)return b;for(int i=0;i<m;i++)b=max(b,U(z,i,n-1));return b;}
D R(D own,D b,const D*T,int n){D z[4]={own,b,0,0};for(int i=2;i<m;i++)z[i]=T[i-2];return V(z,n+1)-U(z,0,n);}
struct Anchor{const char*name;int m,L,n,kind;D f[3],g[3],v[3],z[3],c[4],value;};
int anchors(){ l=log(1.5);
 const Anchor A[]={
  {"independent",3,2,3,0,{.25,.75},{.8,.2},{-1,2},{1.5,1,.5},{1,1,1,1},83571./40000},
  {"independent",3,2,3,1,{.25,.75},{.8,.2},{-1,2},{1.5,1,.5},{1,1,1,1},300958931./69120000},
  {"independent",3,2,3,2,{.25,.75},{.8,.2},{-1,2},{1.5,1,.5},{1,1,1,1},-4888471./5832000},
  {"one good",3,2,3,0,{.25,.75},{.8,.2},{-1,2},{2,1,1},{0,1,0,0},213./125},
  {"one good",3,2,3,1,{.25,.75},{.8,.2},{-1,2},{2,1,1},{0,1,0,0},21171673./5529600},
  {"one good",3,2,3,2,{.25,.75},{.8,.2},{-1,2},{2,1,1},{0,1,0,0},-11021959./11664000},
  {"three pay-offs",2,3,3,0,{.25,.25,.5},{.6,.2,.2},{-1,0,2},{1.5,1},{1,1,1},97179./80000},
  {"three pay-offs",2,3,3,1,{.25,.25,.5},{.6,.2,.2},{-1,0,2},{1.5,1},{1,1,1},7789699./2880000},
  {"three pay-offs",2,3,3,2,{.25,.25,.5},{.6,.2,.2},{-1,0,2},{1.5,1},{1,1,1},-55211491./58320000}
 }; int N=0; for(const Anchor&a:A){ m=a.m;L=a.L;kind=a.kind; for(int i=0;i<L;i++)f[i]=a.f[i],g[i]=a.g[i],v[i]=a.v[i]; for(int i=0;i<=m;i++)c[i]=a.c[i]; D z[4]={a.z[0],a.z[1],a.z[2],0};
  D x=V(z,a.n)/E(z); if(!(fabs(x-a.value)<=1e-11*(1+fabs(a.value)))){printf("ANCHOR %s, kind %d: %.15g instead of %.15g\n",a.name,kind,x,a.value);return 1;} N++; }
 printf("%d exact values of stop_examples.py reproduced\n",N); CHECK(N==9); return 0;}
const char*nam[5]={"own down","rival up","others up","cross","swap"};
int run(int kd,bool one,int M,int nm,long cases){ kind=kd;m=M; mt19937_64 r(1000*kd+100*one+10*M+nm); auto Un=[&]{return (D)(r()>>11)*0x1p-53;};
 long cnt=0,done[5]={},strict[5]={},bad[5]={}; D wo=0; 
 while(cnt<cases){ int n=(int)(r()%(nm+1)); L=2+(r()%3==0); D sf=0,sg=0; for(int i=0;i<L;i++){f[i]=pow(Un(),1+3*Un())+1e-4;g[i]=pow(Un(),1+3*Un())+1e-4;sf+=f[i];sg+=g[i];v[i]=2*Un()-1;} for(int i=0;i<L;i++)f[i]/=sf,g[i]/=sg; l=3*Un();
  D hf=0,hg=0; for(int i=0;i<L;i++){D h=kind==0?v[i]:kind==1?exp(l*v[i])-1:1-exp(-l*v[i]);hf+=f[i]*h;hg+=g[i]*h;} if(!(hf>0&&hg<0))continue;
  for(int i=0;i<=m;i++)c[i]=one?i==1:1;
  D p=-hg/(hf-hg),sc=p/(1-p);auto X=[&]{D a=Un(),b=Un();return sc*exp(4*(a-.5)*b);}; D a=X(),b=X(),T[2],T2[2];T[0]=T2[0]=X();T[1]=T2[1]=X(); D z[4]={a,b,T[0],T[1]}; D e0=E(z); if(!(e0>0))return 2; cnt++;
  auto chk=[&](int k,D x,D sz){done[k]++;strict[k]+=x>1e-10*sz;if(!(x>=-1e-10*sz)){bad[k]++;if(!(-x/sz<=wo))wo=-x/sz;}};       // !(x>=...) : nan is a failure
  D base=R(a,b,T,n),up=1+Un(); chk(0,R(a/up,b,T,n)-base,e0+base); D q=R(a,b*up,T,n); chk(1,q-base,e0+q); if(m>2){T2[0]*=up;q=R(a,b,T2,n);chk(2,q-base,e0+q);}
  D A=min(a,b),B1=max(a,b),A1=X(),B=X();if(A1>B)swap(A1,B); if(m>2&&max(T2[0],m>3?T2[1]:0)<=B1){D x=R(A,B,T,n)-R(B1,A1,T,n),y=R(A,B,T2,n)-R(B1,A1,T2,n);chk(3,y-x,e0+fabs(x)+fabs(y)+B*e0);}
  D rho=exp(3*(Un()-.5)); D x=R(A,B1*rho,T,n),y=R(B1,A*rho,T,n);chk(4,x-y,e0+x+y);}
 printf("%s, kind %d, %d arms, up to %d plays, %ld cases; claim checked/strict/failed:",one?"one good arm":"independent",kind,m,nm+1,cnt);
 for(int k=0;k<5;k++)printf(" %s %ld/%ld/%ld%s",nam[k],done[k],strict[k],bad[k],k<4?",":"\n");
 for(int k=0;k<5;k++)if(m>2||(k!=2&&k!=3)){ CHECK(done[k]>cases/10); CHECK(strict[k]>cases/50); if(!one)CHECK(bad[k]==0); }
 if(one){ CHECK(bad[0]+bad[1]+bad[2]>0); CHECK(bad[3]>0); } return 0;}
int main(int ac,char**av){ if(ac>2||(ac==2&&strcmp(av[1],"full"))){fputs("usage: stop_claims [full]\n",stderr);return 64;} long F=ac==2?10:1;
 if(anchors()) return 1;
 int runs=0;
 for(int k=0;k<3;k++){ if(run(k,false,2,4,2000*F)||run(k,false,3,3,1500*F)||run(k,false,4,2,1500*F))return 1; runs+=3; }
 for(int k=0;k<3;k++){ if(run(k,true,3,2,3000*F))return 1; runs++; }
 CHECK(runs==12); puts("pass"); }
