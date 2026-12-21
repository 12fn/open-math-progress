// Monte Carlo: uniform random rooted circular genome; histogram of d3 and d4.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>
#include <stdint.h>
typedef unsigned long long u64;
static int n, sgn; static u64 S, SEED=0; static u64 H3[64], H4[64]; static pthread_mutex_t mu=PTHREAD_MUTEX_INITIALIZER;
static inline uint64_t xs(uint64_t *s){ uint64_t x=*s; x^=x<<13; x^=x>>7; x^=x<<17; return *s=x; }
static void *w(void *arg){ uint64_t st = 0x9E3779B97F4A7C15ULL * (1+(uintptr_t)arg+4*SEED) ^ 0xD1B54A32D192ED03ULL;
  u64 h3[64]={0}, h4[64]={0}; int word[128], G[256], B[256]; unsigned char used[256];
  for(int g=0; g<n; g++){ int h=2*g+1, t=2*((g+1)%n); B[h]=t; B[t]=h; }
  for(u64 it=0; it<S; it++){
    word[0]=1; for(int i=1;i<n;i++) word[i]=i+1;
    for(int i=n-1;i>=2;i--){ int j = 1 + (int)(xs(&st) % (uint64_t)i); int t=word[i]; word[i]=word[j]; word[j]=t; }
    if(sgn){ uint64_t r=xs(&st); for(int i=1;i<n;i++){ if(i%63==0) r=xs(&st); if(r&1) word[i]=-word[i]; r>>=1; } }
    for(int i=0;i<n;i++){ int x=word[i], y=word[(i+1)%n]; int gx=abs(x)-1, gy=abs(y)-1;
      int out = x>0?2*gx+1:2*gx, in = y>0?2*gy:2*gy+1; G[out]=in; G[in]=out; }
    memset(used,0,2*n); int d3=0,q=0,r2=0;
    for(int v=0; v<2*n; v++) if(!used[v]){ int len=0, x=v; while(!used[x]){ used[x]=1; int y=G[x]; used[y]=1; len++; x=B[y]; }
      d3+=len/2; q+=len/3; if(len%3==2) r2++; }
    h3[d3]++; h4[q+(r2+1)/2]++; }
  pthread_mutex_lock(&mu); for(int i=0;i<64;i++){H3[i]+=h3[i];H4[i]+=h4[i];} pthread_mutex_unlock(&mu); return 0; }
int main(int c, char **v){ n=atoi(v[1]); sgn=atoi(v[2]); S=strtoull(v[3],0,10); if(c>4) SEED=strtoull(v[4],0,10);
  pthread_t t[4]; for(long i=0;i<4;i++) pthread_create(&t[i],0,w,(void*)i); for(int i=0;i<4;i++) pthread_join(t[i],0);
  printf("%d",n); for(int i=0;i<=n/2;i++) printf(" %llu",H3[i]); printf("\n");
  printf("%d",n); for(int i=0;i<=(n+1)/3;i++) printf(" %llu",H4[i]); printf("\n"); }
