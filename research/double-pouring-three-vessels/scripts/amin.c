// Exact d(a,b,c) for all states of sum n, by forward-closed backward levels. Prints witnesses.
// usage: dist NMIN NMAX MODE ; MODE 0: summary per n; MODE 1: list all states (a<=b<=c) with d>=N+1, N=ceil(log2(n/5))
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static unsigned char *d; static int n;
#define ID(a,b) ((size_t)(a)*(n+1)+(b))
int main(int argc,char**argv){ int NMIN=atoi(argv[1]),NMAX=atoi(argv[2]),MODE=atoi(argv[3]);
  d=malloc((size_t)(NMAX+1)*(NMAX+1));
  for(n=NMIN;n<=NMAX;n++){
    memset(d,255,(size_t)(n+1)*(n+1)); long rem=0;
    for(int a=0;a<=n;a++)for(int b=0;a+b<=n;b++){int c=n-a-b; if(a==0||b==0||c==0)d[ID(a,b)]=0; else rem++;}
    int L=0; int N=0; while(5*(1L<<N)<n) N++;  // 5*2^(N-1) < n <= 5*2^N
    while(rem>0){ L++; long got=0;
      for(int a=1;a<n;a++)for(int b=1;a+b<n;b++){ if(d[ID(a,b)]!=255)continue; int v[3]={a,b,n-a-b}; int ok=0;
        for(int i=0;i<3&&!ok;i++)for(int j=0;j<3&&!ok;j++){ if(i==j||v[i]>v[j])continue; int w[3]={v[0],v[1],v[2]}; w[j]-=w[i]; w[i]*=2; if(d[ID(w[0],w[1])]==L-1)ok=1;}
        if(ok){d[ID(a,b)]=254;got++;} }
      for(int a=1;a<n;a++)for(int b=1;a+b<n;b++) if(d[ID(a,b)]==254)d[ID(a,b)]=L;
      rem-=got; if(!got){printf("STUCK n=%d\n",n);break;} }
    long cnt=0; for(int a=1;a<n;a++)for(int b=a;a+2*b<=n;b++) if(d[ID(a,b)]>=N+1) cnt++;
    printf("n=%d N=%d D=%d wit=%ld",n,N,L,cnt);
    if(MODE==1){ int amin=0,cnt1=0; for(int a=1;a<n&&(!amin||a==1);a++)for(int b=a;a+2*b<=n;b++) if(d[ID(a,b)]>=N+1){ if(!amin)amin=a; if(a==1)cnt1++;} printf(" amin=%d cnt1=%d",amin,cnt1);}
    printf("\n");
  } return 0; }
