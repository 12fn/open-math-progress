// Brute force: all rooted circular genomes (gene 1 first, +), literal breakpoint graph.
// usage: brute n signed(0/1)  -> prints d3 row and d4 row (from cycle lengths)
#include <stdio.h>
#include <stdlib.h>
#include <pthread.h>
#include <string.h>
typedef unsigned long long u64;
static int n, sgn; static int nextjob = 0; static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static u64 R3[40], R4[40];
static void eval(const int *word, u64 *r3, u64 *r4){
  // extremities: gene g(0-based) tail 2g, head 2g+1
  int G[64], B[64], used[64];
  for(int i=0;i<n;i++){ int x=word[i], y=word[(i+1)%n];
    int gx = abs(x)-1, gy = abs(y)-1;
    int out = x>0 ? 2*gx+1 : 2*gx; int in = y>0 ? 2*gy : 2*gy+1;
    G[out]=in; G[in]=out; }
  for(int g=0; g<n; g++){ int h=2*g+1, t=2*((g+1)%n); B[h]=t; B[t]=h; }
  memset(used,0,sizeof(int)*2*n);
  int d3=0, q=0, r2=0;
  for(int v=0; v<2*n; v++) if(!used[v]){ int len=0, w=v;
    while(!used[w]){ used[w]=1; int x=G[w]; used[x]=1; len++; w=B[x]; }
    d3 += len/2; q += len/3; if(len%3==2) r2++; }
  r3[d3]++; r4[q + (r2+1)/2]++;
}
static void *worker(void *arg){
  u64 r3[40]={0}, r4[40]={0};
  for(;;){ pthread_mutex_lock(&mu); int j = nextjob++; pthread_mutex_unlock(&mu);
    if(j >= n-1) break;
    int second = j+2; int rest[64], m=0;
    for(int g=2; g<=n; g++) if(g!=second) rest[m++]=g;
    // Heap's algorithm over rest
    int c[64]; memset(c,0,sizeof c);
    int word[64];
    int nmask = sgn ? (1<<(n-1)) : 1;
    #define VISIT { word[0]=1; word[1]=second; for(int t=0;t<m;t++) word[t+2]=rest[t]; \
      for(int mask=0; mask<nmask; mask++){ int w2[64]; w2[0]=1; for(int t=1;t<n;t++) w2[t] = (mask>>(t-1)&1) ? -word[t] : word[t]; eval(w2,r3,r4);} }
    if(n==2){ word[0]=1; word[1]=2; int nm = sgn?2:1; for(int mask=0;mask<nm;mask++){int w2[2]={1, mask?-2:2}; eval(w2,r3,r4);} continue; }
    VISIT
    int i=0;
    while(i<m){ if(c[i]<i){ if(i%2==0){int t=rest[0];rest[0]=rest[i];rest[i]=t;} else {int t=rest[c[i]];rest[c[i]]=rest[i];rest[i]=t;}
        VISIT c[i]++; i=0; } else { c[i]=0; i++; } }
  }
  pthread_mutex_lock(&mu); for(int i=0;i<40;i++){R3[i]+=r3[i]; R4[i]+=r4[i];} pthread_mutex_unlock(&mu);
  return 0;
}
int main(int argc, char **argv){ n=atoi(argv[1]); sgn=atoi(argv[2]);
  if(n==1){ printf("%d 1\n%d 1\n",n,n); return 0; }
  pthread_t th[4]; for(int i=0;i<4;i++) pthread_create(&th[i],0,worker,0); for(int i=0;i<4;i++) pthread_join(th[i],0);
  printf("%d",n); for(int i=0;i<=n/2;i++) printf(" %llu",R3[i]); printf("\n");
  printf("%d",n); for(int i=0;i<=(n+1)/3;i++) printf(" %llu",R4[i]); printf("\n");
}
