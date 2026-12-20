// Independent brute-force enumerator of level-k generators (audit).
// Directed acyclic multigraphs: root (0,2); k hybrids (2,0)/(2,1); tree vertices (1,2);
// underlying undirected multigraph 2-connected (no cut vertex). Counted up to isomorphism.
// Method: orderly generation over "greedy" topological orders in which vertex keys
// (max parent index, min parent index, type) are nondecreasing; accept a sequence iff it is
// the lexicographically least such encoding of its graph (branch & bound over tie choices).
// usage: ./gen_audit k t part parts      (t = number of tree vertices; sinks s = t-k+2)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
static int K,T,N,PART=0,PARTS=1; static const int SPLIT=6;
static int typ[24], p0[24], p1[24], key[24], cap[24];
static long long cnt=0, generated=0, bicon=0; static long long subtreeId=0;
static inline int mk(int mx,int mn,int ty){return (mx*32+mn)*2+ty;}
// ---- canonicity check
static int nidx[24], chN[24], ch[24][4];
static int cmpDFS(int j){ // returns -1 if a smaller encoding exists, 0 otherwise
  if(j==N) return 0;
  int best=1<<30; int cand[24], nc=0;
  for(int u=1;u<N;u++) if(nidx[u]<0){
    int a=nidx[p0[u]], b=(typ[u]==2? nidx[p1[u]]: a); if(a<0||b<0) continue;
    int mx=a>b?a:b, mn=a<b?a:b; int kk=mk(mx,mn,typ[u]==2);
    if(kk<best){best=kk;nc=0;} if(kk==best) cand[nc++]=u; }
  if(best<key[j]) return -1; if(best>key[j]) return 0;
  for(int i=0;i<nc;i++){ nidx[cand[i]]=j; int r=cmpDFS(j+1); nidx[cand[i]]=-1; if(r<0) return -1; }
  return 0; }
static bool canonical(){ for(int i=0;i<N;i++) nidx[i]=-1; nidx[0]=0; return cmpDFS(1)==0; }
// ---- 2-connectivity (undirected), via bitmask BFS removing each vertex
static uint32_t adj[24];
static bool connectedWithout(int x){ uint32_t all=((1u<<N)-1)&~(x>=0?(1u<<x):0); int s=__builtin_ctz(all);
  uint32_t seen=1u<<s, fr=seen; while(fr){ int v=__builtin_ctz(fr); fr&=fr-1; uint32_t nb=adj[v]&all&~seen; seen|=nb; fr|=nb;} return seen==all; }
static bool biconnected(){ for(int i=0;i<N;i++) adj[i]=0;
  for(int u=1;u<N;u++){ adj[u]|=1u<<p0[u]; adj[p0[u]]|=1u<<u; if(typ[u]==2){adj[u]|=1u<<p1[u]; adj[p1[u]]|=1u<<u;} }
  if(!connectedWithout(-1)) return false; if(N<=2) return true;
  for(int x=0;x<N;x++) if(!connectedWithout(x)) return false; return true; }
static void gen(int j,int tl,int hl,int D){ // tl/hl: tree/hybrids left; D: mandatory free stubs
  if(j==SPLIT){ long long id=subtreeId++; if(id%PARTS!=PART) return; }
  if(j==N){ if(D!=0||tl||hl) return; generated++; if(!biconnected()) return; bicon++; if(canonical()) cnt++; return; }
  if(D+tl>2*hl) return;
  int prev=key[j-1];
  // tree vertex
  if(tl) for(int p=0;p<j;p++) if(cap[p]>0){ int kk=mk(p,p,0); if(kk<prev) continue;
      typ[j]=1;p0[j]=p;p1[j]=p;key[j]=kk; int dm=(typ[p]!=2); cap[p]--; cap[j]=2;
      gen(j+1,tl-1,hl,D-dm+2); cap[p]++; }
  if(hl) for(int q=0;q<j;q++) if(cap[q]>0) for(int p=0;p<=q;p++){ if(p==q){ if(cap[p]<2) continue; } else if(cap[p]<1) continue;
      int kk=mk(q,p,1); if(kk<prev) continue;
      typ[j]=2;p0[j]=p;p1[j]=q;key[j]=kk; int dm=(typ[p]!=2)+(typ[q]!=2); cap[p]--;cap[q]--; cap[j]=1;
      gen(j+1,tl,hl-1,D-dm); cap[p]++;cap[q]++; }
}
int main(int argc,char**argv){ K=atoi(argv[1]); T=atoi(argv[2]); if(argc>4){PART=atoi(argv[3]);PARTS=atoi(argv[4]);}
  N=1+T+K; typ[0]=0; cap[0]=2; key[0]=-1;
  gen(1,T,K,2);
  printf("k=%d t=%d sinks=%d part=%d/%d generated=%lld biconnected=%lld classes=%lld\n",K,T,T-K+2,PART,PARTS,generated,bicon,cnt);
}
