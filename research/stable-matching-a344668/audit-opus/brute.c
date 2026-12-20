/* Exact recomputation of A344668(n) for n<=4, without the uniqueness lemma.
   mode full (n<=3): every profile, every one of n! matchings tested for stability directly.
   mode fixed (n<=4): profiles where the identity is stable; unique iff man-proposing GS
   and woman-proposing GS both return the identity (lattice: unique iff M-opt == W-opt). */
#include "common.h"
static int n;
static int stable(const int*m,const int*w,const int*p){ /* p[i]=woman of man i */
  int pinv[MAXN]; for(int i=0;i<n;i++)pinv[p[i]]=i;
  for(int i=0;i<n;i++)for(int j=0;j<n;j++){
    if(RANKOF[m[i]][j]<RANKOF[m[i]][p[i]] && RANKOF[w[j]][i]<RANKOF[w[j]][pinv[j]])return 0;}
  return 1;
}
int main(int argc,char**argv){
  n=atoi(argv[1]); const char*mode=argv[2]; gen_perms(n);
  if(!strcmp(mode,"full")){
    /* count profiles by number of stable matchings */
    int m[MAXN],w[MAXN]; long long hist[64]={0}; long long total=0;
    long long nprof=1; for(int i=0;i<2*n;i++)nprof*=NP;
    for(long long code=0;code<nprof;code++){
      long long c=code; for(int i=0;i<n;i++){m[i]=c%NP;c/=NP;} for(int j=0;j<n;j++){w[j]=c%NP;c/=NP;}
      int cnt=0; for(int k=0;k<NP;k++) cnt+=stable(m,w,PERM[k]);
      hist[cnt]++; total++;
      /* cross-check GS: M-opt==W-opt iff cnt==1 */
      int a[MAXN],b[MAXN],binv[MAXN]; gs(n,m,w,a); gs(n,w,m,b); for(int j=0;j<n;j++)binv[b[j]]=j;
      int eq=1; for(int i=0;i<n;i++) if(a[i]!=binv[i])eq=0;
      if(eq!=(cnt==1)){printf("GS criterion mismatch\n");return 1;}
      if(!stable(m,w,a)||!stable(m,w,binv)){printf("GS unstable\n");return 1;}
    }
    printf("n=%d profiles=%lld; exactly-one=%lld\n",n,total,hist[1]);
    for(int k=0;k<64;k++) if(hist[k]) printf("  #stable=%d : %lld\n",k,hist[k]);
    return 0;
  }
  /* fixed identity */
  int id[MAXN]; for(int i=0;i<n;i++)id[i]=i;
  long long nmen=1; for(int i=0;i<n;i++)nmen*=NP;
  unsigned long long F=0, Istable=0;
  #pragma omp parallel for schedule(dynamic,64) reduction(+:F,Istable)
  for(long long code=0;code<nmen;code++){
    int m[MAXN],w[MAXN]; long long c=code; for(int i=0;i<n;i++){m[i]=c%NP;c/=NP;}
    int forb[MAXN]={0}; /* forb[j]: men i who prefer j to own partner i */
    for(int i=0;i<n;i++)for(int j=0;j<n;j++) if(RANKOF[m[i]][j]<RANKOF[m[i]][i]) forb[j]|=1<<i;
    int valid[MAXN][720], nv[MAXN];
    for(int j=0;j<n;j++){ nv[j]=0; for(int k=0;k<NP;k++){ int ok=1;
        for(int i=0;i<n;i++) if((forb[j]>>i&1) && RANKOF[k][i]<RANKOF[k][j]) {ok=0;break;}
        if(ok) valid[j][nv[j]++]=k; } }
    int idx[MAXN]={0}; int empty=0; for(int j=0;j<n;j++) if(!nv[j]) empty=1;
    if(empty) continue;
    for(;;){
      for(int j=0;j<n;j++) w[j]=valid[j][idx[j]];
      Istable++;
      int a[MAXN],b[MAXN]; gs(n,m,w,a); int ok=1; for(int i=0;i<n;i++) if(a[i]!=i){ok=0;break;}
      if(ok){ gs(n,w,m,b); for(int j=0;j<n;j++) if(b[j]!=j){ok=0;break;} }
      F+=ok;
      int t=0; while(t<n && ++idx[t]==nv[t]){idx[t]=0;t++;} if(t==n)break;
    }
  }
  unsigned long long fact=1; for(int i=2;i<=n;i++)fact*=i;
  printf("n=%d F_n=%llu a(n)=n!*F_n=%llu (profiles with identity stable: %llu)\n",n,F,F*fact,Istable);
  return 0;
}
