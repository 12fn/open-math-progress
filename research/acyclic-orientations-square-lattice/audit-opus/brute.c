// Brute force: for m x n vertex grid, enumerate all 2^E orientations, count
// (a) acyclic orientations, (b) acyclic with vertex 0 as unique source, (c) acyclic with vertex k as unique source,
// (d) number of distinct face forward-count vectors among acyclic orientations (hashed into a set).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
int m,n,V,E; int eu[64],ev[64];
int main(int argc,char**argv){
  m=atoi(argv[1]); n=atoi(argv[2]); int alt=atoi(argv[3]); V=m*n; E=0;
  for(int i=0;i<m;i++)for(int j=0;j<n;j++){int v=i*n+j;
    if(j+1<n){eu[E]=v;ev[E]=v+1;E++;}
    if(i+1<m){eu[E]=v;ev[E]=v+n;E++;}}
  // faces: (i,j) with corners v=i*n+j, v+1, v+n+1, v+n ; ccw traversal v->v+1->v+1+n->v+n->v
  int F=(m-1)*(n-1); int fe[64][4], fdir[64][4];
  for(int i=0;i<m-1;i++)for(int j=0;j<n-1;j++){int f=i*(n-1)+j; int v=i*n+j;
    int a[4]={v,v+1,v+1+n,v+n};
    for(int k=0;k<4;k++){int x=a[k],y=a[(k+1)%4]; for(int e=0;e<E;e++){
       if(eu[e]==x&&ev[e]==y){fe[f][k]=e;fdir[f][k]=1;} if(eu[e]==y&&ev[e]==x){fe[f][k]=e;fdir[f][k]=0;}}}}
  long long nac=0,n0=0,nalt=0;
  // hash set of face vectors (base-4 packed into 64 bits; F<=31)
  size_t HS=1<<26; uint64_t*H=calloc(HS,8); long long distinct=0; long long distinct_u0=0;
  int indeg[64]; uint64_t outm[64];
  for(uint64_t mask=0; mask < (1ULL<<E); mask++){
    // bit=1: eu->ev
    for(int v=0;v<V;v++){indeg[v]=0;outm[v]=0;}
    for(int e=0;e<E;e++){int a=eu[e],b=ev[e]; if(!((mask>>e)&1)){int t=a;a=b;b=t;} indeg[b]++; outm[a]|=1ULL<<b;}
    // Kahn
    int deg[64]; memcpy(deg,indeg,sizeof(deg)); int st[64],sp=0,cnt=0,src=0,s0=0,sa=0;
    for(int v=0;v<V;v++) if(!deg[v]){st[sp++]=v;src++; if(v==0)s0=1; if(v==alt)sa=1;}
    while(sp){int v=st[--sp];cnt++; uint64_t o=outm[v]; while(o){int w=__builtin_ctzll(o);o&=o-1; if(--deg[w]==0)st[sp++]=w;}}
    if(cnt<V) continue;
    nac++; int u0 = (src==1&&s0); if(u0)n0++; if(src==1&&sa)nalt++;
    uint64_t key=1;
    for(int f=0;f<F;f++){int c=0; for(int k=0;k<4;k++){int e=fe[f][k]; int fw=((mask>>e)&1)==fdir[f][k]; c+=fw;} key=key*4+c;}
    uint64_t h=(key*0x9E3779B97F4A7C15ULL)>>(64-26);
    while(H[h] && H[h]!=key) h=(h+1)&(HS-1);
    if(!H[h]){H[h]=key;distinct++;}
  }
  printf("%dx%d E=%d acyclic=%lld a0(root0)=%lld a0(root%d)=%lld distinct_face_vectors=%lld\n",m,n,E,nac,n0,alt,nalt,distinct);
}
