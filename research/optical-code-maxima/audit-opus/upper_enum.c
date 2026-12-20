/* Independent exhaustive one-word check (Opus audit).
   For each v, enumerate every k-subset of Z_v up to translation, normalised so that
   0 is the point FOLLOWING a largest circular gap (differs from the authors' shortest-gap
   anchor). Tracks folded distances directly: a pair at distance d<v/2 contributes one
   representation each to directed d and -d, so directed multiplicity == pairs at distance d;
   a pair at d=v/2 contributes 2 to directed v/2. Autocorrelation<=2  <=>  cnt[d]<=2 (d<v/2),
   cnt[v/2]<=1. Reports every admissible word with |D|<=m. Usage: upper_enum k m vlo vhi */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int K, M, V, N;
typedef struct { int cnt[400]; int a[16]; int nD, s1; long long found, nodes; } St;
static int fold(int d){ d%=V; if(d<0)d+=V; return d< V-d? d : V-d; }
static int add(St*s,int x,int l){ /* add point x as index l; return 0 if violates */
  int ok=1;
  for(int i=0;i<l;i++){ int d=fold(x-s->a[i]); int c=++s->cnt[d];
    int cap = (2*d==V)?1:2;
    if(c==1){ s->nD++; if(2*d!=V) s->s1++; } else if(c==2){ s->s1--; }
    if(c>cap) ok=0; }
  s->a[l]=x; return ok;
}
static void rem(St*s,int x,int l){
  for(int i=0;i<l;i++){ int d=fold(x-s->a[i]); int c=s->cnt[d]--;
    if(c==1){ s->nD--; if(2*d!=V) s->s1--; } else if(c==2){ s->s1++; } }
}
static void rec(St*s,int l,int gmax){ /* l points placed */
  s->nodes++;
  int P=l*(l-1)/2;
  if(s->nD>M) return;
  if(N-P > s->s1 + 2*(M - s->nD)) return;
  if(l==K){ if(V - s->a[K-1] >= gmax){ s->found++;
      if(s->found<=5){ printf("FOUND v=%d |D|=%d :",V,s->nD); for(int i=0;i<K;i++)printf(" %d",s->a[i]); printf("\n"); } }
    return; }
  for(int x=s->a[l-1]+1; x<V; x++){
    int g=x-s->a[l-1]; int gm= g>gmax?g:gmax;
    if(x + (K-1-l) > V - gm) break; /* last gap must be >= every gap */
    int ok=add(s,x,l);
    if(ok) rec(s,l+1,gm);
    rem(s,x,l);
  }
}
int main(int c,char**argv){
  K=atoi(argv[1]); M=atoi(argv[2]); int lo=atoi(argv[3]), hi=atoi(argv[4]); N=K*(K-1)/2;
  int fail=0;
  for(V=lo;V<=hi;V++){
    long long tf=0,tn=0;
    #pragma omp parallel for schedule(dynamic,1) reduction(+:tf,tn)
    for(int a1=1;a1<V;a1++){
      St s; memset(&s,0,sizeof s); s.a[0]=0;
      if(a1 + (K-2) > V - a1) continue;
      if(add(&s,a1,1)) rec(&s,2,a1);
      tf+=s.found; tn+=s.nodes;
    }
    printf("k=%d v=%d m=%d words_with_|D|<=m=%lld nodes=%lld\n",K,V,M,tf,tn); fflush(stdout);
    if(tf) fail=1;
  }
  return fail;
}
