// Written by the second AI referee, in a separate session on another machine, before that session opened our programs. Published unchanged apart from this header.
// Usage: ref_search SECONDS
// Referee's minimiser: random local search over schedules (k-subsets), n up to 32. Every visited schedule is tested:
// J>=2: D>=Dg.  J=1: D=0 or D>=Dg.  J=0: all called -> D=0 or D>=r^2; g<=r+1 -> D>=r^2 always.
// Lemma 9, (6), (7) are tested on every visited all-called schedule with D>=1 for J=0,1. 'conf' counts schedules reaching each branch.
#include <bits/stdc++.h>
using namespace std;typedef unsigned U;int n,k,q,g,r,m,J,Dg;mt19937_64 rg(7);U c[40];long tests=0,l9=0,neg=0,comp1=0,caseI=0,eq=0,II2=0,heavy=0;
#define PC __builtin_popcount
int deficit(){U K[32];for(int i=0;i<n;i++)K[i]=1u<<i;for(int t=0;t<m;t++){U u=0;for(U x=c[t];x;x&=x-1)u|=K[__builtin_ctz(x)];for(U x=c[t];x;x&=x-1)K[__builtin_ctz(x)]=u;}int D=n*n;for(int i=0;i<n;i++)D-=PC(K[i]);return D;}
void die(const char*s){printf("FAIL %s n=%d k=%d m=%d:",s,n,k,m);for(int t=0;t<m;t++)printf(" %x",c[t]);puts("");exit(1);}
void check(int D){tests++;U all=0;for(int t=0;t<m;t++)all|=c[t];bool ac=PC(all)==n;
 if(J>=2&&D<Dg)die("thm1");if(J==1&&D>0&&D<Dg)die("thm2");if(J==0&&D<Dg&&g<=r+1)die("thm3");if(J==0&&ac&&D>0&&D<Dg)die("thm3ac");if(D==Dg)eq++;if(J==1&&D==0)comp1++;
 if(J>1||!ac||D==0)return;
 // comparabilities
 static U d[40];U E=0,L=0,Anc[40]={0};int al[40],be[40];
 for(int s=0;s<m;s++){U R=c[s];d[s]=1u<<s;for(int t=s+1;t<m;t++)if(R&c[t])R|=c[t],d[s]|=1u<<t;al[s]=n-PC(R);if(!al[s])E|=1u<<s;}
 U first[40]={0},last[40]={0};{U seen=0;for(int t=0;t<m;t++)first[t]=c[t]&~seen,seen|=c[t];seen=0;for(int t=m-1;t>=0;t--)last[t]=c[t]&~seen,seen|=c[t];}
 for(int t=0;t<m;t++){U a=0;int f=0;for(int s=0;s<=t;s++)if(d[s]>>t&1)a|=1u<<s,f+=PC(first[s]);Anc[t]=a;be[t]=n-f;if(!be[t])L|=1u<<t;}
 if(E&L)die("E and L meet");int A=g-1-PC(E),B=g-1-PC(L);U mid=((1u<<m)-1)&~E&~L;if(A<J||B<J||PC(mid)!=A+B-J)die("middle");
 int z[40],y[40],ny=0,nz=0;for(int t=0;t<m;t++)z[t]=B-PC(d[t]&mid),y[t]=A-PC(Anc[t]&mid);
 bool any0=false,neg1=false;int hc=0;
 for(int t=0;t<m;t++)if(last[t]&&!(L>>t&1)){if(E&~Anc[t])die("E in Anc");if(be[t]<r+q*y[t])die("(6)");U C=mid&~Anc[t];if(PC(C)!=B-J+y[t])die("|C|");
  if(y[t]<0)neg1=true;if(y[t]>=1)hc+=PC(last[t]);
  for(int cc=-1;cc<=m;cc++){int T=0;for(int s=0;s<m;s++)if(C>>s&1&&B-z[s]>=cc)T++;if(T&&T>PC(C)-cc+1)die("Lemma 9");l9++;}
  for(int s=0;s<m;s++)if(first[s]&&!(d[s]>>t&1)){if(y[t]+z[s]<J)die("(7)");if(al[s]<r+q*z[s])die("(6s)");if(z[s]<0)neg1=true;if(!((C|L)>>s&1))die("place");}}
 if(J==1){if(neg1){neg++;if(hc<r)II2++;}else caseI++;}}
int main(int a,char**v){double lim=atof(v[1]);auto t0=chrono::steady_clock::now();long inst=0;map<int,int> minover;map<array<int,3>,int> best;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<lim){q=1+rg()%6;k=q+1;g=2+rg()%8;r=1+rg()%q;n=1+(g-1)*q+r;J=rg()%4;m=2*g-2-J;if(n>32||m<g||m>30)continue;inst++;
  Dg=r*r+2*r*q*J+q*q*J*(J-1)/2;
  // start: gather/scatter, or random
  int mode=rg()%3;vector<int>p(n);iota(p.begin(),p.end(),0);
  if(mode==0){for(int t=0;t<m;t++){shuffle(p.begin(),p.end(),rg);c[t]=0;for(int i=0;i<k;i++)c[t]|=1u<<p[i];}}
  else if(mode==1){for(int t=0;t<m;t++){int w=t<m/2?t:m-1-t;c[t]=1;for(int i=0;i<q;i++)c[t]|=1u<<(1+(w*q+i)%(n-1));while(PC(c[t])<k)c[t]|=1u<<(rg()%n);}}
  else {for(int t=0;t<m;t++){c[t]=0;int h=m/2;if(t<h)for(int i=0;i<k;i++)c[t]|=1u<<((t*k+i)%n);else for(int i=0;i<n&&PC(c[t])<k;i++)if((i/k+i)%max(1,m-h)==t-h)c[t]|=1u<<i;while(PC(c[t])<k)c[t]|=1u<<(rg()%n);}}
  int D=deficit();check(D);double T=3.0;int lo=D;for(int it=0;it<4000;it++){T*=0.9985;int t=rg()%m;U old=c[t],o2=0;int t2=-1;if(rg()%5==0){t2=rg()%m;o2=c[t2];swap(c[t],c[t2]);}else{int x,y;do x=rg()%n;while(!(c[t]>>x&1));do y=rg()%n;while(c[t]>>y&1);c[t]^=1u<<x^1u<<y;}
   int N=deficit();check(N);if(N<=D||exp((D-N)/T)>(rg()%1000000)/1e6)D=N;else{if(t2>=0){c[t2]=o2;}c[t]=old;}
   if(D>0)lo=min(lo,D);if(D==0&&J==0){for(int z=0;z<2;z++){int tt=rg()%m;int x,y;do x=rg()%n;while(!(c[tt]>>x&1));do y=rg()%n;while(c[tt]>>y&1);c[tt]^=1u<<x^1u<<y;}D=deficit();check(D);}}
  if(lo==Dg)minover[J]++;}
 printf("instances %ld schedules %ld Lemma9 tests %ld; J=1: branch II %ld (II.2-type c<r: %ld), branch I %ld, complete at 2g-3: %ld; D=Dg hit %ld times; instances reaching Dg by J:",inst,tests,l9,neg,II2,caseI,comp1,eq);for(auto&x:minover)printf(" J%d:%d",x.first,x.second);puts("");}
