#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include "net.h"
#define N 17
#define M (1<<N)
typedef unsigned __int128 u128;
static u128 F[M]; static int dp1[M], dp2[M]; static int par[M];
static int swapsPerm(const int*p0){int p[N];memcpy(p,p0,sizeof p);int s=0;
 for(int k=0;k<NC;k++){int a=A[k],b=B[k]; if(p[a]>p[b]){int t=p[a];p[a]=p[b];p[b]=t;s++;}} return s;}
static int pc(u128 x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
static uint64_t rs=88172645463325252ULL; static uint64_t rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
/* edge cost via distinguished key: key r at position i, keys in S smaller, others larger */
static int wkey(int S,int i){int c[N];for(int j=0;j<N;j++)c[j]=(S>>j&1)?0:2; c[i]=1; int s=0;
 for(int k=0;k<NC;k++){int a=A[k],b=B[k]; if(c[a]>c[b]){ if(c[a]==1||c[b]==1) if(c[a]==1? c[b]<1 : 0){} 
   /* swap whose smaller key is the distinguished one: c[b]==1 and c[a]==2 */
   if(c[b]==1&&c[a]==2)s++; int t=c[a];c[a]=c[b];c[b]=t;}} return s;}
int main(int argc,char**argv){
 /* 0-1 principle: input bit j = value on wire j */
 long bad=0;
 for(int m=0;m<M;m++){int v[N];for(int j=0;j<N;j++)v[j]=m>>j&1;
  u128 f=0; for(int k=0;k<NC;k++){int a=A[k],b=B[k]; if(v[a]>v[b]){f|=((u128)1)<<k;int t=v[a];v[a]=v[b];v[b]=t;}}
  for(int j=0;j+1<N;j++) if(v[j]>v[j+1]){bad++;break;}
  /* F indexed by S = set of zeros = complement of m */
  F[(M-1)^m]=f; }
 printf("binary inputs not sorted: %ld\n",bad);
 int w[N]={14,7,11,16,3,12,9,5,1,13,10,6,2,15,8,4,0};
 printf("witness swaps: %d\n",swapsPerm(w));
 /* DP 1: threshold identity */
 dp1[0]=0; for(int T=1;T<M;T++){int best=-1,bi=-1;for(int i=0;i<N;i++)if(T>>i&1){int S=T^(1<<i);int v=dp1[S]+pc(F[T]&~F[S]);if(v>best){best=v;bi=i;}}dp1[T]=best;par[T]=bi;}
 printf("DP(threshold) max = %d\n",dp1[M-1]);
 /* reconstruct a maximizer */
 int p[N];int T=M-1;for(int r=N-1;r>=0;r--){int i=par[T];p[i]=r;T^=1<<i;}
 printf("DP maximizer:");for(int j=0;j<N;j++)printf(" %d",p[j]);printf("  direct swaps=%d\n",swapsPerm(p));
 /* DP 2: distinguished-key edge cost (independent edge computation) */
 long mism=0; dp2[0]=0; for(int T=1;T<M;T++){int best=-1;for(int i=0;i<N;i++)if(T>>i&1){int S=T^(1<<i);int wk=wkey(S,i);if(wk!=pc(F[T]&~F[S]))mism++;int v=dp2[S]+wk;if(v>best)best=v;}dp2[T]=best;}
 printf("DP(key) max = %d ; edge mismatches threshold-vs-key = %ld\n",dp2[M-1],mism);
 /* compare with their potential: P(S) must be >= dp(S)? (valid potential dominates longest path) */
 FILE*fp=fopen("../cert/potential.bin","rb");unsigned char*P=malloc(M);fread(P,1,M,fp);fclose(fp);
 long dom=0,eq=0;for(int S=0;S<M;S++){if(P[S]<dp1[S])dom++; if(P[S]==dp1[S])eq++;}
 printf("their P below longest-path value at %ld subsets (should be 0); equal at %ld\n",dom,eq);
 /* random check of the identity on permutations */
 int maxr=0; for(int t=0;t<200000;t++){int q[N];for(int j=0;j<N;j++)q[j]=j;for(int j=N-1;j>0;j--){int k=rnd()%(j+1);int x=q[j];q[j]=q[k];q[k]=x;}
  int S=0,s=0;for(int r=0;r<N;r++){int i=0;while(q[i]!=r)i++;int S2=S|1<<i;s+=pc(F[S2]&~F[S]);S=S2;}
  int d=swapsPerm(q); if(d!=s){printf("IDENTITY FAIL\n");return 1;} if(d>maxr)maxr=d;}
 printf("identity ok on 200000 random perms; random max %d\n",maxr);
 /* simulated annealing over permutations, direct simulation */
 int gbest=0; for(int run=0;run<200;run++){int q[N];for(int j=0;j<N;j++)q[j]=j;for(int j=N-1;j>0;j--){int k=rnd()%(j+1);int x=q[j];q[j]=q[k];q[k]=x;}
  int cur=swapsPerm(q);double Tm=3.0;for(int it=0;it<200000;it++){int a=rnd()%N,b=rnd()%N;if(a==b)continue;int x=q[a];q[a]=q[b];q[b]=x;int nv=swapsPerm(q);
   if(nv>=cur|| (double)(rnd()%1000000)/1e6 < __builtin_exp((nv-cur)/Tm)) cur=nv; else {x=q[a];q[a]=q[b];q[b]=x;}
   if(cur>gbest)gbest=cur; Tm*=0.99997;}}
 printf("SA best over 200 runs x 200k moves: %d\n",gbest);
 /* structured families: reversal, all rotations/reflections of reversal, all 2-swap neighbours of witness, all adjacent-3-cycles */
 int rv[N];for(int j=0;j<N;j++)rv[j]=N-1-j;printf("reverse input swaps: %d\n",swapsPerm(rv));
 int nb=0;for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=0;c<N;c++)for(int d=c+1;d<N;d++){int q[N];memcpy(q,w,sizeof q);int x=q[a];q[a]=q[b];q[b]=x;x=q[c];q[c]=q[d];q[d]=x;int v=swapsPerm(q);if(v>nb)nb=v;}
 printf("max over all double transpositions of witness: %d\n",nb);
 return 0;}
