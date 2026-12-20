// Audit solver 2: literal bitmask states over {2..n}; exact reductions applied at every state:
//  (1) disjunctive sum over comparability components (Sprague-Grundy xor);
//  (2) an isolated point contributes xor 1 (it is *1);
//  (3) twin cancellation: two maximal elements with identical strict down-sets in S are deleted;
//  (4) group cancellation: prime groups p,q>=11 with identical cofactor profiles are deleted.
// (3),(4) are order-automorphisms with downward-closed fixed set => G(S)=G(fixed set).
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <vector>
using namespace std;
typedef unsigned __int128 u128;
int n; u128 mult[130], divs[130], adj[130]; // mult[x]: multiples incl x; divs[x]: divisors incl x
vector<int> gp; // primes >= 11
static inline u128 bit(int x){ return (u128)1<<x; }
static inline int ctz(u128 v){ uint64_t lo=(uint64_t)v; return lo? __builtin_ctzll(lo) : 64+__builtin_ctzll((uint64_t)(v>>64)); }
static inline int popc(u128 v){ return __builtin_popcountll((uint64_t)v)+__builtin_popcountll((uint64_t)(v>>64)); }
// hash table: key = state (bits 0..127, but only bits 2..n used, n<=126); store value in bits 0..1? bits 0,1 unused (numbers start at 2)
// store value+1 in bits 0 and 1 is not enough; use separate byte array.
size_t cap; u128* keys; uint8_t* vals; size_t used=0;
static inline size_t hsh(u128 k){ uint64_t a=(uint64_t)k, b=(uint64_t)(k>>64); uint64_t h=a*0x9E3779B97F4A7C15ULL ^ (b*0xC2B2AE3D27D4EB4FULL); h^=h>>29; h*=0xBF58476D1CE4E5B9ULL; h^=h>>32; return h&(cap-1); }
int lookup(u128 k){ size_t i=hsh(k); while(keys[i]){ if(keys[i]==k) return vals[i]; i=(i+1)&(cap-1);} return -1; }
void insert(u128 k,int v){ if(used*10>cap*8){ fprintf(stderr,"table full\n"); exit(3);} size_t i=hsh(k); while(keys[i]) i=(i+1)&(cap-1); keys[i]=k; vals[i]=v; used++; }
// reduce: returns (residual state, xor accumulator) with all cancellations applied
u128 reduce(u128 S, int &acc){
  bool ch=true;
  while(ch){ ch=false;
    // group cancellation
    for(size_t a=0;a<gp.size();a++){ int p=gp[a]; u128 Pa=S&mult[p]; if(!Pa) continue;
      for(size_t b=a+1;b<gp.size();b++){ int q=gp[b]; u128 Qb=S&mult[q]; if(!Qb) continue;
        bool same=true; for(int i=1;p*i<=n;i++){ bool x=(S>>(p*i))&1, y= q*i<=n ? (bool)((S>>(q*i))&1):false; if(x!=y){same=false;break;} }
        for(int i=1;q*i<=n && same;i++) if(p*i>n && ((S>>(q*i))&1)) same=false;
        if(same){ S&=~(Pa|Qb); ch=true; break; } }
    }
    // maximal elements, isolated points, twins
    u128 maxs=0; for(u128 t=S;t;t&=t-1){ int x=ctz(t); if((S&mult[x])==bit(x)) maxs|=bit(x); }
    for(u128 t=maxs;t;t&=t-1){ int x=ctz(t); if(!((S>>x)&1)) continue; u128 dx=S&divs[x]&~bit(x);
      if(!dx){ // isolated (maximal and no divisors present)
        S&=~bit(x); acc^=1; ch=true; continue; }
      for(u128 u=t&(t-1);u;u&=u-1){ int y=ctz(u); if(!((S>>y)&1)) continue; if((S&divs[y]&~bit(y))==dx){ S&=~(bit(x)|bit(y)); ch=true; break; } } }
  }
  return S;
}
int gc(u128 C);
int gs(u128 S){ int acc=0; S=reduce(S,acc);
  while(S){ int x=ctz(S); u128 c=bit(x), fr=c; while(fr){ u128 nb=0; for(u128 f=fr;f;f&=f-1) nb|=adj[ctz(f)]; nb&=S&~c; c|=nb; fr=nb; }
    acc^=gc(c); S&=~c; }
  return acc; }
int gc(u128 C){ // connected, reduced component (may be reducible further after split; gs handles)
  int v=lookup(C); if(v>=0) return v;
  uint64_t seen[4]={0,0,0,0};
  for(u128 t=C;t;t&=t-1){ int x=ctz(t); int w=gs(C&~mult[x]); seen[w>>6]|=1ULL<<(w&63); }
  int m=0; while(seen[m>>6]>>(m&63)&1) m++;
  insert(C,m); return m; }
bool isprime(int p){ if(p<2) return 0; for(int d=2;d*d<=p;d++) if(p%d==0) return 0; return 1; }
int main(int argc,char**argv){
  n=atoi(argv[1]); int lg=atoi(argv[2]); cap=(size_t)1<<lg;
  keys=(u128*)calloc(cap,16); vals=(uint8_t*)malloc(cap); if(!keys||!vals) return 2;
  for(int x=2;x<=n;x++){ mult[x]=divs[x]=adj[x]=0; for(int y=2;y<=n;y++){ if(y%x==0) mult[x]|=bit(y); if(x%y==0) divs[x]|=bit(y); if(x!=y&&(x%y==0||y%x==0)) adj[x]|=bit(y);} }
  for(int p=11;p<=n;p++) if(isprime(p)) gp.push_back(p);
  u128 full=0; for(int x=2;x<=n;x++) full|=bit(x);
  int root=gs(full); printf("%d %d",n,root);
  for(int x=2;x<=n;x++) printf(" %d",gs(full&~mult[x]));
  printf("\n"); fprintf(stderr,"# %d states %zu\n",n,used); return 0; }
