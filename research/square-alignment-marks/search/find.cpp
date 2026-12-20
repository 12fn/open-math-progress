// Anneal packets of pixels. A packet is a singleton or an orbit of transpose.
// Use the short shifts for suggestions. Rescore exactly before saving.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
using namespace std;
uint64_t seed;
uint32_t rng(){seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;return seed>>16;}
int pick(int n){return uint64_t(rng())*n>>32;}
double unit(){return (rng()+.5)*0x1p-32;}
constexpr int M=400,L=256;
int n,N,S,J,q[L],del[L],x[M+1],start[M],other[M],a[L],b[L];
struct Pair {uint16_t i,j;};
Pair nbr[M][L];
int crossid[M][M];
int best=0,bsthist[M],hits=0;
int id(int r,int c){return (r<0||c<0||r>=n||c>=n)?N:r*n+c;}
void report(int trial,int t){
 int w=count(x,x+N,1),h[M]={},lo=w;
 for(int r=0;r<n;r++)for(int c=r?1-n:1;c<n;c++){
  int d=w;
  for(int i=0;i<n-r;i++)for(int j=max(0,-c);j<n-max(0,c);j++)
   d-=x[i*n+j]*x[(i+r)*n+j+c];
  if(d<best)return;
  h[d]++;lo=min(lo,d);
 }
 if(lo==best&&!lexicographical_compare(h,h+M,bsthist,bsthist+M))return;
 best=lo;copy(h,h+M,bsthist);
 printf("# n %d Q %d p %d s %d count %d %d %d trial %d step %d\n",n,lo,w,w-lo,h[lo]*2,h[lo+1]*2,h[lo+2]*2,trial,t);
 for(int i=0;i<N;i++)printf("%d%s",x[i],(i+1)%n?"":"\n");
 fflush(stdout);
}

void initdiff(int i,int sign,int *v){
 for(int s=0;s<S;s++){
  auto p=nbr[i][s];v[s]=sign*(1-x[p.i]-x[p.j]);
 }
}
void adddiff(int i,int sign,int *v){
 for(int s=0;s<S;s++){
  auto p=nbr[i][s];v[s]+=sign*(1-x[p.i]-x[p.j]);
 }
}
int main(int argc,char **argv){
 // n seed runs steps startT endT alpha swap-probability transpose? shift-radius
 n=atoi(argv[1]);N=n*n;
 seed=strtoull(argv[2],0,10)*0x2545F4914F6CDD1Dull;
 int runs=atoi(argv[3]),steps=atoi(argv[4]);
 double T0=atof(argv[5]),T1=atof(argv[6]),alpha=atof(argv[7]),sw=atof(argv[8]);
 bool sym=atoi(argv[9]); int radius=atoi(argv[10]);
 for(int i=0;i<=N;i++)fill(crossid[i],crossid[i]+M,L-1);
 for(int r=0;r<n;r++)for(int c=r?1-n:1;c<n;c++){
  if(r+abs(c)>radius || (sym && abs(c)>r))continue;
  a[S]=r;b[S]=c;
  for(int u=0;u<N;u++){
   int i=id(u/n+r,u%n+c),j=id(u/n-r,u%n-c);
   nbr[u][S]={(uint16_t)i,(uint16_t)j};
   if(i<N)crossid[u][i]=crossid[i][u]=S;
  }
  S++;
 }
 for(int i=0;i<N;i++){
  int j=sym?(i%n*n+i/n):i;
  if(i<=j){start[J]=i;other[J]=i==j?N:j;J++;}
 }
 double wt[2*M];
 for(int i=0;i<2*M;i++)wt[i]=exp((M-i)*alpha);
 
 for(int k=0;k<runs;k++){
  for(int j=0;j<J;j++){
   int i=start[j];
   x[i]=unit()<(i<n||i>=N-n||i%n==0||i%n==n-1?.9:.45);
   if(other[j]<N)x[other[j]]=x[i];
  }
  for(int s=0;s<S;s++){
   q[s]=0;
   for(int i=0;i<N;i++)q[s]+=x[i]*(1-x[nbr[i][s].i]);
  }
  double temp=T0,factor=pow(T1/T0,1./steps);
  double old=0;for(int s=0;s<S;s++)old+=wt[q[s]+M];
  for(int t=0;t<steps;t++,temp*=factor){
   int g=pick(J),i=start[g],j=other[g],z=1-2*x[i];
   int u=N,v=N;
   if(unit()<sw){
    int f=pick(J);u=start[f];v=other[f];if(x[u]==x[i])continue;
   }
   initdiff(i,z,del);
   del[L-1]=0;
   if(j<N){adddiff(j,z,del);del[crossid[i][j]]--;}
   if(u<N){
    adddiff(u,-z,del);del[crossid[i][u]]++;del[crossid[j][u]]++;
    if(v<N){adddiff(v,-z,del);del[crossid[i][v]]++;del[crossid[j][v]]++;del[crossid[u][v]]--;}
   }
   double ne=0;
   for(int s=0;s<S;s++)ne+=wt[q[s]+M+del[s]];
   if(ne<=old||log(ne/old)<-alpha*temp*log(unit())){
    old=ne;
    x[i]^=1;if(j<N)x[j]^=1;if(u<N)x[u]^=1;if(v<N)x[v]^=1;
    for(int s=0;s<S;s++)q[s]+=del[s];
    if(old<=wt[best+M]*bsthist[best]+(S-bsthist[best])*wt[best+1+M] && (t%3==0||old<wt[best+M]||best==0)){
     int m=*min_element(q,q+S);
     if(m>best||(m==best&&count(q,q+S,best)<=bsthist[best]))report(k,t);
    }
   }
  }
 }
}
