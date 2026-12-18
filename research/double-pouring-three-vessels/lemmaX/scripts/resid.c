// Exhaustive check of the residual sums (the set R_M of proof.md, where the explicit witness w(n) fails).
// For each even n in [NMIN,NMAX] with M = max{M: 5*2^M < n} such that there is k = 2 (mod 4), 2<=k<=M-1,
// 2^(k+1) | n-2^(M-k) < 6*2^M:  compute by exhaustive backward levels the number of states (a<=b<=c, a>=1)
// of sum n that are NOT (M+1)-pourable, and print one.  "wit=0" would be a counterexample to Conjecture 17.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static unsigned char *d; static long n;
#define ID(a,b) ((size_t)(a)*(n+1)+(b))
int main(int argc,char**argv){ long NMIN=atol(argv[1]),NMAX=atol(argv[2]);
  d=malloc((size_t)(NMAX+1)*(NMAX+1)); long cnt=0,fail=0;
  for(n=NMIN;n<=NMAX;n++){ if(n&1) continue; int M=0; while(5*(1L<<(M+1))<n)M++; long U=1L<<M; int flag=0;
    for(int k=2;k<=M-1;k+=4){ long m=n-(1L<<(M-k)); if(m%(1L<<(k+1))==0 && m<6*U) flag=1; }
    if(!flag) continue; cnt++;
    memset(d,255,(size_t)(n+1)*(n+1));
    for(long a=0;a<=n;a++){ d[ID(a,0)]=0; d[ID(a,n-a)]=0; d[ID(0,a)]=0; }
    for(int L=1;L<=M+1;L++){
      for(long a=1;a<n;a++)for(long b=1;a+b<n;b++){ if(d[ID(a,b)]!=255)continue; long v[3]={a,b,n-a-b}; int ok=0;
        for(int i=0;i<3&&!ok;i++)for(int j=0;j<3&&!ok;j++){ if(i==j||v[i]>v[j])continue; long w[3]={v[0],v[1],v[2]}; w[j]-=w[i]; w[i]*=2; if(d[ID(w[0],w[1])]==L-1)ok=1;}
        if(ok)d[ID(a,b)]=254; }
      for(long a=1;a<n;a++)for(long b=1;a+b<n;b++) if(d[ID(a,b)]==254)d[ID(a,b)]=L; }
    long wit=0,ea=0,eb=0; for(long a=1;a<n;a++)for(long b=a;a+2*b<=n;b++) if(d[ID(a,b)]==255){ if(!wit){ea=a;eb=b;} wit++; }
    if(!wit) fail++;
    printf("n=%ld M=%d wit=%ld example=(%ld,%ld,%ld)%s\n",n,M,wit,ea,eb,n-ea-eb,wit?"":"  <-- COUNTEREXAMPLE TO CONJECTURE"); fflush(stdout); }
  fprintf(stderr,"range [%ld,%ld]: residual sums=%ld, without witness=%ld\n",NMIN,NMAX,cnt,fail); return 0; }
