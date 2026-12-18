// list b-intervals of witnesses (1,b,n-1-b) (b<=c) : d>=N+1
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static unsigned char *d; static int n;
#define ID(a,b) ((size_t)(a)*(n+1)+(b))
int main(int argc,char**argv){ int NMIN=atoi(argv[1]),NMAX=atoi(argv[2]),STEP=atoi(argv[3]); int A=argc>4?atoi(argv[4]):1;
  d=malloc((size_t)(NMAX+1)*(NMAX+1));
  for(n=NMIN;n<=NMAX;n+=STEP){
    memset(d,255,(size_t)(n+1)*(n+1)); long rem=0;
    for(int a=0;a<=n;a++)for(int b=0;a+b<=n;b++){int c=n-a-b; if(a==0||b==0||c==0)d[ID(a,b)]=0; else rem++;}
    int L=0; int N=0; while(5*(1L<<N)<n) N++;
    while(rem>0){ L++; long got=0;
      for(int a=1;a<n;a++)for(int b=1;a+b<n;b++){ if(d[ID(a,b)]!=255)continue; int v[3]={a,b,n-a-b}; int ok=0;
        for(int i=0;i<3&&!ok;i++)for(int j=0;j<3&&!ok;j++){ if(i==j||v[i]>v[j])continue; int w[3]={v[0],v[1],v[2]}; w[j]-=w[i]; w[i]*=2; if(d[ID(w[0],w[1])]==L-1)ok=1;}
        if(ok){d[ID(a,b)]=254;got++;} }
      for(int a=1;a<n;a++)for(int b=1;a+b<n;b++) if(d[ID(a,b)]==254)d[ID(a,b)]=L;
      rem-=got; if(!got)break; }
    printf("n=%d U=%d:",n,1<<(N-1)); int st=-1;
    for(int b=1;b<=n-A-1;b++){ int w=(d[ID(A,b)]>=N+1); if(w&&st<0)st=b; if(!w&&st>=0){ if(st==b-1)printf(" %d",st); else printf(" %d-%d",st,b-1); st=-1;} }
    printf("\n"); } return 0; }
