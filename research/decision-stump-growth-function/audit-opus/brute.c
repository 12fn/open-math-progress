// Independent brute force / search for the decision-stump growth function.
// A sample in general position is a tuple of l permutations (one per feature);
// a stump x_i <= theta (either orientation) yields the prefix/suffix sets of a permutation.
// We count unordered nontrivial partitions {S, S^c} (canonical: side containing point 0).
// Usage: brute ex m l      -> exhaustive max (first perm fixed = identity, others up to reversal, i<j<..)
//        brute hc m l iters restarts seed -> hill climbing max
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int M, L;
static uint32_t *stamp; static uint32_t cur = 0;
static int nperm; static uint16_t (*pre)[16]; // prefix masks of each canonical perm

static long long binom(int n, int k){ long long r=1; for(int i=1;i<=k;i++) r=r*(n-k+i)/i; return r; }
static long long formula(int m,int l){ long long s=0; for(int k=1;k<m;k++){ long long b=binom(m,k); s+= (2LL*l<b?2LL*l:b);} return s/2; }

static inline int canon(int mask){ return (mask&1)?mask:(((1<<M)-1)^mask); }

static int count_masks(uint16_t **ps, int n){
  cur++; int c=0;
  for(int i=0;i<n;i++) for(int j=1;j<M;j++){ int k=canon(ps[i][j]); if(stamp[k]!=cur){stamp[k]=cur;c++;} }
  return c;
}

static void prefixes(const int *p, uint16_t *out){ int s=0; out[0]=0; for(int j=0;j<M;j++){ s|=1<<p[j]; out[j+1]=s; } }

// enumerate all perms of M in lex order
static int perms[40320][9];
static int np=0;
static void genperm(int *a,int k){ if(k==M){ memcpy(perms[np++],a,sizeof(int)*M); return;} for(int i=k;i<M;i++){ int t=a[k];a[k]=a[i];a[i]=t; genperm(a,k+1); t=a[k];a[k]=a[i];a[i]=t; } }

static uint64_t rng=88172645463325252ULL; static inline uint64_t xr(){ rng^=rng<<13; rng^=rng>>7; rng^=rng<<17; return rng; }

int main(int argc,char**argv){
  const char*mode=argv[1]; M=atoi(argv[2]); L=atoi(argv[3]);
  stamp=calloc(1<<M,sizeof(uint32_t));
  long long F=formula(M,L);
  if(!strcmp(mode,"ex")){
    int a[12]; for(int i=0;i<M;i++)a[i]=i; genperm(a,0);
    // keep perms with p[0]<p[M-1] (reversal gives same sides)
    pre=malloc(sizeof(*pre)*np); nperm=0;
    for(int i=0;i<np;i++) if(perms[i][0]<perms[i][M-1]) prefixes(perms[i],pre[nperm++]);
    uint16_t id[16]; int ida[12]; for(int i=0;i<M;i++)ida[i]=i; prefixes(ida,id);
    int best=0; long long cnt=0; uint16_t *ps[8]; ps[0]=id;
    int idx[8]; int k=L-1;
    // combinations with repetition of k from nperm (non-decreasing indices)
    for(int i=0;i<k;i++) idx[i]=0;
    if(k==0){ best=count_masks(ps,1); cnt=1; }
    else while(1){
      for(int i=0;i<k;i++) ps[i+1]=pre[idx[i]];
      int c=count_masks(ps,L); cnt++; if(c>best)best=c;
      int i=k-1; while(i>=0 && idx[i]==nperm-1) i--; if(i<0)break; idx[i]++; for(int j=i+1;j<k;j++) idx[j]=idx[i];
    }
    printf("ex m=%d l=%d tuples=%lld max=%d formula=%lld %s\n",M,L,cnt,best,F,best==F?"MATCH":"MISMATCH");
  } else {
    long iters=atol(argv[4]); int restarts=atoi(argv[5]); rng ^= (uint64_t)atoll(argv[6])*0x9E3779B97F4A7C15ULL;
    int P[64][12]; uint16_t pr[64][16]; uint16_t *ps[64]; for(int i=0;i<L;i++) ps[i]=pr[i];
    int best=0;
    for(int r=0;r<restarts && best<F;r++){
      for(int i=0;i<L;i++){ for(int j=0;j<M;j++)P[i][j]=j; for(int j=M-1;j>0;j--){int q=xr()%(j+1);int t=P[i][j];P[i][j]=P[i][q];P[i][q]=t;} prefixes(P[i],pr[i]); }
      int c=count_masks(ps,L);
      for(long it=0;it<iters && c<F;it++){
        int f=xr()%L, a=xr()%M, b=xr()%M; if(a==b) continue;
        int t=P[f][a];P[f][a]=P[f][b];P[f][b]=t; prefixes(P[f],pr[f]);
        int c2=count_masks(ps,L);
        if(c2>=c || (xr()%1000)<3){ c=c2; } else { t=P[f][a];P[f][a]=P[f][b];P[f][b]=t; prefixes(P[f],pr[f]); }
        if(c>best) best=c;
      }
      if(c>best)best=c;
    }
    if(best>F){ printf("VIOLATION\n"); }
    printf("hc m=%d l=%d max_found=%d formula=%lld %s\n",M,L,best,F,best==F?"MATCH":(best>F?"EXCEEDS":"BELOW"));
  }
  return 0;
}
