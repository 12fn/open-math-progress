/* Monte Carlo estimate of P(unique stable matching) for uniform random profiles.
   Uniqueness test: man-proposing GS matching == woman-proposing GS matching (lattice argument),
   no use of the pointer-graph lemma. Usage: mc n samples seed */
#include "common.h"
static uint64_t s[4];
static inline uint64_t rotl(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
static inline uint64_t nxt(void){ /* xoshiro256** */
  uint64_t r=rotl(s[1]*5,7)*9, t=s[1]<<17; s[2]^=s[0]; s[3]^=s[1]; s[1]^=s[2]; s[0]^=s[3]; s[2]^=t; s[3]=rotl(s[3],45); return r;}
static uint64_t sm(uint64_t*x){uint64_t z=(*x+=0x9e3779b97f4a7c15ULL); z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL; z=(z^(z>>27))*0x94d049bb133111ebULL; return z^(z>>31);}
int main(int argc,char**argv){
  int n=atoi(argv[1]); long long N=atoll(argv[2]); uint64_t seed=strtoull(argv[3],0,10);
  for(int i=0;i<4;i++)s[i]=sm(&seed);
  gen_perms(n);
  long long hit=0;
  for(long long t=0;t<N;t++){
    int m[MAXN],w[MAXN],a[MAXN],b[MAXN];
    for(int i=0;i<n;i++) m[i]=(int)(((unsigned __int128)nxt()*NP)>>64);
    for(int j=0;j<n;j++) w[j]=(int)(((unsigned __int128)nxt()*NP)>>64);
    gs(n,m,w,a); gs(n,w,m,b); /* b[j]=man of woman j */
    int eq=1; for(int i=0;i<n;i++) if(b[a[i]]!=i){eq=0;break;}
    hit+=eq;
  }
  printf("%d %lld %lld\n",n,N,hit); return 0;
}
