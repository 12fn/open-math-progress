// My brute force (adapted from my base-audit brute.c): every rooted signed circular word
// (gene 1 first, positive), literal breakpoint graph vs identity, joint histogram of
// (#odd half-lengths, #len==1 mod 3, #len==2 mod 3). usage: brutej n
#include <stdio.h>
#include <stdlib.h>
#include <pthread.h>
#include <string.h>
typedef unsigned long long u64;
static int n; static int nextjob = 0; static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static u64 J[14][14][14];
static void eval(const int *word, u64 (*j)[14][14]){
  int G[64], B[64], used[64];
  for(int i=0;i<n;i++){ int x=word[i], y=word[(i+1)%n];
    int gx=abs(x)-1, gy=abs(y)-1;
    int out = x>0 ? 2*gx+1 : 2*gx; int in = y>0 ? 2*gy : 2*gy+1;
    G[out]=in; G[in]=out; }
  for(int g=0; g<n; g++){ int h=2*g+1, t=2*((g+1)%n); B[h]=t; B[t]=h; }
  memset(used,0,sizeof(int)*2*n);
  int o=0,r1=0,r2=0;
  for(int v=0; v<2*n; v++) if(!used[v]){ int len=0, w=v;
    while(!used[w]){ used[w]=1; int x=G[w]; used[x]=1; len++; w=B[x]; }
    o += len&1; r1 += (len%3==1); r2 += (len%3==2); }
  j[o][r1][r2]++;
}
static void *worker(void *arg){
  u64 (*j)[14][14] = calloc(14*14*14, sizeof(u64));
  for(;;){ pthread_mutex_lock(&mu); int jb = nextjob++; pthread_mutex_unlock(&mu);
    if(jb >= n-1) break;
    int second = jb+2; int rest[64], m=0;
    for(int g=2; g<=n; g++) if(g!=second) rest[m++]=g;
    int c[64]; memset(c,0,sizeof c); int word[64];
    int nmask = 1<<(n-1);
    #define VISIT { word[0]=1; word[1]=second; for(int t=0;t<m;t++) word[t+2]=rest[t]; \
      for(int mask=0; mask<nmask; mask++){ int w2[64]; w2[0]=1; for(int t=1;t<n;t++) w2[t] = (mask>>(t-1)&1) ? -word[t] : word[t]; eval(w2,j);} }
    VISIT
    int i=0;
    while(i<m){ if(c[i]<i){ if(i%2==0){int t=rest[0];rest[0]=rest[i];rest[i]=t;} else {int t=rest[c[i]];rest[c[i]]=rest[i];rest[i]=t;}
        VISIT c[i]++; i=0; } else { c[i]=0; i++; } }
  }
  pthread_mutex_lock(&mu); for(int a=0;a<14;a++)for(int b=0;b<14;b++)for(int d=0;d<14;d++) J[a][b][d]+=j[a][b][d]; pthread_mutex_unlock(&mu);
  free(j); return 0;
}
int main(int argc, char **argv){ n=atoi(argv[1]);
  if(n==1){ printf("1 1 1 0 1\n"); return 0; }
  pthread_t th[4]; for(int i=0;i<4;i++) pthread_create(&th[i],0,worker,0); for(int i=0;i<4;i++) pthread_join(th[i],0);
  for(int a=0;a<14;a++)for(int b=0;b<14;b++)for(int d=0;d<14;d++) if(J[a][b][d]) printf("%d %d %d %d %llu\n",n,a,b,d,J[a][b][d]);
}
