/* AUDIT: direct exhaustive scan. Compiled into nauty's geng as OUTPROC.
   Every determinant of a matrix of order<=21 with rows of at most three ones has
   |det|<=3^(21/2)<102276, so residues modulo P=1000003 decide zero exactly and
   recover the integer. No kernels, no subdivision reductions, no F2/F3 filters. */
#include "gtools.h"
#include <stdlib.h>
#define P 1000003LL
static nauty_counter tot,ns,hit,hitbip,hit32;
static long long inv(long long a){long long r=1,e=P-2;a%=P;if(a<0)a+=P;while(e){if(e&1)r=r*a%P;a=a*a%P;e>>=1;}return r;}
static int N;
static unsigned long long cntdet[128];
static long long detmod(graph*g,int n,int skip){
  long long M[24][24];int r=0;
  for(int i=0;i<n;i++)if(i!=skip){int c=0;for(int j=0;j<n;j++)if(j!=skip)M[r][c++]=(g[i]&bit[j])?1:0;r++;}
  long long d=1;
  for(int i=0;i<r;i++){int t=i;while(t<r&&!M[t][i])t++;if(t==r)return 0;
    if(t!=i){for(int j=i;j<r;j++){long long x=M[i][j];M[i][j]=M[t][j];M[t][j]=x;}d=P-d;}
    d=d*M[i][i]%P;int need=0;for(int u=i+1;u<r;u++)if(M[u][i])need=1;
    if(!need)continue;
    long long q=inv(M[i][i]);
    for(int u=i+1;u<r;u++)if(M[u][i]){long long f=(P-M[u][i]*q%P)%P;for(int v=i;v<r;v++)if(M[i][v])M[u][v]=(M[u][v]+f*M[i][v])%P;}
  }
  return d>P/2?d-P:d;
}
void scan(FILE*f,graph*g,int n){
  N=n;tot++;
  for(int i=0;i<n;i++)if(detmod(g,n,i))return;
  long long d=detmod(g,n,-1);
  if(!d)return;
  hit++;
  /* bipartite? */
  int col[32];for(int i=0;i<n;i++)col[i]=-1;int q[32],e=1,bip=1;q[0]=0;col[0]=0;
  for(int i=0;i<e;i++)for(int j=0;j<n;j++)if(g[q[i]]&bit[j]){if(col[j]<0)col[j]=!col[q[i]],q[e++]=j;else if(col[j]==col[q[i]])bip=0;}
  if(bip)hitbip++;
  else if(getenv("SHOW"))writeg6(f,g,1,n);
}
void sumup(nauty_counter a,double t){fprintf(stderr,"SCAN n=%d tested=%llu NSSD=%llu bipartite=%llu nonbipartite=%llu cpu=%.1f\n",N,(unsigned long long)tot,(unsigned long long)hit,(unsigned long long)hitbip,(unsigned long long)(hit-hitbip),t);}
