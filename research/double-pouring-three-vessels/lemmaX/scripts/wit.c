// All M-safe states (witnesses) of sum n, for n in R_M (or all even n if ALL=1), exhaustive backward levels.
// usage: wit NMIN NMAX STEP [ALL]   output: lines "n M count: a,b a,b ..." (a<=b<=c)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static unsigned char *d; static long n;
#define ID(a,b) ((size_t)(a)*(n+1)+(b))
int main(int argc,char**argv){ long NMIN=atol(argv[1]),NMAX=atol(argv[2]),STEP=atol(argv[3]); int ALL=argc>4?atoi(argv[4]):0;
  d=malloc((size_t)(NMAX+1)*(NMAX+1));
  for(n=NMIN;n<=NMAX;n+=STEP){ int M=0; while(5*(1L<<(M+1))<n)M++; long U=1L<<M; int flag=0;
    if(!(n&1)) for(int k=2;k<=M-1;k+=4){ long m=n-(1L<<(M-k)); if(m%(1L<<(k+1))==0 && m<6*U) flag=1; }
    if(!flag&&!ALL) continue;
    // d[a][b]: 0 = unsafe-known, 1 = unknown(safe so far). store only a<=b<=c canonical? simpler: full table of bits
    memset(d,1,(size_t)(n+1)*(n+1));
    for(long a=0;a<=n;a++)for(long b=0;a+b<=n;b++){ long c=n-a-b; if(a==0||b==0||c==0||a==b||b==c||a==c) d[ID(a,b)]=0; }
    for(int L=1;L<=M;L++){ // after L rounds: d=1 iff L-safe
      for(long a=1;a<n;a++)for(long b=1;a+b<n;b++){ if(!(d[ID(a,b)]&1))continue; long v[3]={a,b,n-a-b}; int ok=1;
        for(int i=0;i<3&&ok;i++)for(int j=0;j<3&&ok;j++){ if(i==j||v[i]>v[j])continue; long w[3]={v[0],v[1],v[2]}; w[j]-=w[i]; w[i]*=2; if(!(d[ID(w[0],w[1])]&1))ok=0;}
        if(!ok)d[ID(a,b)]|=2; }
      for(long a=1;a<n;a++)for(long b=1;a+b<n;b++) if(d[ID(a,b)]&2)d[ID(a,b)]=0; }
    long wit=0; for(long a=1;a<n;a++)for(long b=a;a+2*b<=n;b++) if(d[ID(a,b)]) wit++;
    printf("%ld %d %ld:",n,M,wit);
    for(long a=1;a<n;a++)for(long b=a;a+2*b<=n;b++) if(d[ID(a,b)]) printf(" %ld,%ld",a,b);
    printf("\n"); fflush(stdout); }
  return 0; }
