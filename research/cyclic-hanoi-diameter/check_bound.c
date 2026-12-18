// Exhaustive check of Theorem 2 of proof.md for the cyclic p-peg Hanoi digraph with n disks:
//   for ALL pairs of states (s,t), with c = peg of the largest disk in t and h = d(0^n,(p-1)^n),
//     d(s,t) <= h - sum_i ((s(i)-c-1) mod p) - sum_i ((c-t(i)) mod p),
// hence diameter = h, attained only by (c+1)^n -> c^n.  Also checks Theorem 1's corollary
//     d(s,t) <= d((c+1)^n,t) - sum_i ((s(i)-c-1) mod p).
// usage: check_bound p n     (all sources; targets all). Exit code 0 iff every check passes.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <omp.h>
int p,n; uint32_t pw[20],N;
int main(int argc,char**argv){ p=atoi(argv[1]); n=atoi(argv[2]);
  pw[0]=1; for(int i=1;i<=n;i++) pw[i]=pw[i-1]*p; N=pw[n];
  uint32_t*nb=malloc(4ull*N*p); uint8_t*deg=calloc(N,1);
  for(uint32_t x=0;x<N;x++){ int top[8]; for(int i=0;i<p;i++) top[i]=n; uint32_t y=x; for(int d=0;d<n;d++){int pg=y%p;y/=p; if(top[pg]==n) top[pg]=d;}
    for(int i=0;i<p;i++){ if(top[i]==n) continue; int j=(i+1)%p; if(top[j]<top[i]) continue; nb[(uint64_t)x*p+deg[x]++]=x+(j-i)*(int)pw[top[i]]; }}
  // S1[c][x] = sum_i ((x(i)-c-1) mod p),  S2[c][x] = sum_i ((c-x(i)) mod p)
  uint16_t*S1=malloc(2ull*N*p),*S2=malloc(2ull*N*p);
  for(uint32_t x=0;x<N;x++) for(int c=0;c<p;c++){ int a=0,b=0; uint32_t y=x; for(int d=0;d<n;d++){int pg=y%p;y/=p; a+=((pg-c-1)%p+p)%p; b+=((c-pg)%p+p)%p;} S1[(uint64_t)x*p+c]=a; S2[(uint64_t)x*p+c]=b; }
  uint32_t perf[8]; for(int c=0;c<p;c++){ perf[c]=0; for(int i=0;i<n;i++) perf[c]+=c*pw[i]; }
  // distances from every perfect state
  uint16_t*dp=malloc(2ull*N*p); uint32_t*q0=malloc(4*N);
  for(int c=0;c<p;c++){ uint16_t*dist=dp+(uint64_t)c*N; memset(dist,0xff,2*N); uint32_t h=0,t=0; q0[t++]=perf[c]; dist[perf[c]]=0;
    while(h<t){uint32_t x=q0[h++]; for(int k=0;k<deg[x];k++){uint32_t z=nb[(uint64_t)x*p+k]; if(dist[z]==0xffff){dist[z]=dist[x]+1;q0[t++]=z;}} } }
  int H=dp[perf[p-1]]; // d(0^n,(p-1)^n)
  long bad=0, tight=0, diamhits=0; int diam=0;
  #pragma omp parallel reduction(+:bad,tight,diamhits) reduction(max:diam)
  { uint16_t*dist=malloc(2*N); uint32_t*q=malloc(4*N);
    #pragma omp for schedule(dynamic,16)
    for(uint32_t s=0;s<N;s++){ memset(dist,0xff,2*N); uint32_t h=0,t=0; q[t++]=s; dist[s]=0;
      while(h<t){uint32_t x=q[h++]; for(int k=0;k<deg[x];k++){uint32_t z=nb[(uint64_t)x*p+k]; if(dist[z]==0xffff){dist[z]=dist[x]+1;q[t++]=z;}}}
      for(uint32_t x=0;x<N;x++){ int c=n?x/pw[n-1]:0; int d=dist[x]; if(d==0xffff){bad++;continue;}
        int b2=H-(int)S1[(uint64_t)s*p+c]-(int)S2[(uint64_t)x*p+c];
        int b1=(int)dp[(uint64_t)((c+1)%p)*N+x]-(int)S1[(uint64_t)s*p+c];
        if(d>b2||d>b1) bad++; if(d==b2) tight++;
        if(d>diam) diam=d; if(d==H){ if(!(s==perf[(c+1)%p]&&x==perf[c])) bad++; diamhits++; } } }
    free(dist); free(q); }
  printf("p=%d n=%d states=%u h=d(0^n,(p-1)^n)=%d diameter=%d pairs_at_diameter=%ld (expected %d) violations=%ld pairs_with_equality_in_Thm2=%ld\n",p,n,N,H,diam,diamhits,p,bad,tight);
  return !(bad==0&&diam==H&&diamhits==p); }
