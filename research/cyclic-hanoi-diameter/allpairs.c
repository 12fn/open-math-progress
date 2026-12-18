// all-pairs BFS in cyclic p-peg Hanoi digraph; sources restricted to largest disk on peg 0 (rotation symmetry).
// usage: allpairs p n slack  -> prints diameter, count of pairs within slack of the diameter, and those pairs;
// also table M[k][a][b]: max d over s=0 a.., t=k b.. (a,b = second-largest disk pegs)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <omp.h>
int p,n; uint32_t pw[20],N;
static void word(uint32_t x,char*b){ for(int i=n-1;i>=0;i--) *b++='0'+(x/pw[i])%p; *b=0; }
int main(int argc,char**argv){ p=atoi(argv[1]); n=atoi(argv[2]); int slack=atoi(argv[3]);
  pw[0]=1; for(int i=1;i<=n;i++) pw[i]=pw[i-1]*p; N=pw[n];
  uint32_t*nb=malloc(4ull*N*p); uint8_t*deg=calloc(N,1);
  for(uint32_t x=0;x<N;x++){ int top[8]; for(int i=0;i<p;i++) top[i]=n; uint32_t y=x; for(int d=0;d<n;d++){int pg=y%p;y/=p; if(top[pg]==n) top[pg]=d;}
    for(int i=0;i<p;i++){ if(top[i]==n) continue; int j=(i+1)%p; if(top[j]<top[i]) continue; nb[(uint64_t)x*p+deg[x]++]=x+(j-i)*(int)pw[top[i]]; }}
  uint32_t S=N/p; int gbest=0; int M[8][8][8]; memset(M,0,sizeof M);
  int *ecc=malloc(4*S);
  #pragma omp parallel
  { uint16_t*dist=malloc(2*N); uint32_t*q=malloc(4*N); int LM[8][8][8]; memset(LM,0,sizeof LM);
    #pragma omp for schedule(dynamic,16)
    for(uint32_t s=0;s<S;s++){ memset(dist,0xff,2*N); uint32_t h=0,t=0; q[t++]=s; dist[s]=0;
      while(h<t){uint32_t x=q[h++]; for(int k=0;k<deg[x];k++){uint32_t z=nb[(uint64_t)x*p+k]; if(dist[z]==0xffff){dist[z]=dist[x]+1;q[t++]=z;}}}
      int e=dist[q[t-1]]; ecc[s]=e; int a=n>=2?(s/pw[n-2])%p:0;
      for(uint32_t x=0;x<N;x++){ int k=x/pw[n-1]; int b=n>=2?(x/pw[n-2])%p:0; if(dist[x]>LM[k][a][b]) LM[k][a][b]=dist[x]; }
    }
    #pragma omp critical
    for(int k=0;k<p;k++)for(int a=0;a<p;a++)for(int b=0;b<p;b++) if(LM[k][a][b]>M[k][a][b]) M[k][a][b]=LM[k][a][b];
    free(dist); free(q);
  }
  for(uint32_t s=0;s<S;s++) if(ecc[s]>gbest) gbest=ecc[s];
  printf("p=%d n=%d diameter=%d\n",p,n,gbest);
  for(int k=0;k<p;k++){ printf("k=%d (rows a = peg of 2nd largest in s, cols b = in t)\n",k); for(int a=0;a<p;a++){ for(int b=0;b<p;b++) printf(" %6d",M[k][a][b]); printf("\n"); } }
  // near-extremal pairs: rerun BFS for sources with ecc >= gbest-slack
  long cnt=0; uint16_t*dist=malloc(2*N); uint32_t*q=malloc(4*N); char b1[32],b2[32];
  for(uint32_t s=0;s<S;s++) if(ecc[s]>=gbest-slack){ memset(dist,0xff,2*N); uint32_t h=0,t=0; q[t++]=s; dist[s]=0;
      while(h<t){uint32_t x=q[h++]; for(int k=0;k<deg[x];k++){uint32_t z=nb[(uint64_t)x*p+k]; if(dist[z]==0xffff){dist[z]=dist[x]+1;q[t++]=z;}}}
      for(uint32_t x=0;x<N;x++) if(dist[x]>=gbest-slack){ cnt++; if(cnt<=400){ word(s,b1); word(x,b2); printf("%s -> %s : %d\n",b1,b2,dist[x]); } } }
  printf("pairs within %d of diameter (sources with largest on peg 0): %ld\n",slack,cnt);
  return 0; }
