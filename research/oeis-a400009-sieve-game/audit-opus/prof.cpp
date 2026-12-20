// Audit solver. State = (7-smooth base down-set, set of odd-multiplicity profiles of prime groups p>=11).
// Pair cancellation: swapping two prime groups with identical profiles is an automorphism whose fixed set
// is downward closed (Fenner-Rogers Lemma 2.21 / own proof in AUDIT.md), so identical profiles cancel.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <vector>
#include <unordered_map>
using namespace std;
typedef unsigned __int128 u128;
struct H { size_t operator()(const u128&k) const { uint64_t a=(uint64_t)k, b=(uint64_t)(k>>64); return a*0x9E3779B97F4A7C15ULL ^ (b+0x632BE59BD9B4E019ULL+(a<<6)+(a>>2)); } };
int n; vector<int> base; int idx[200]; uint64_t bmult[64]; // multiples within base
uint64_t profdiv[64][7]; // for base elt x: cofactor mask removed (cofactors 1..6 bits0..5)
unordered_map<u128,uint8_t,H> memo;
static inline uint64_t profmove(uint64_t P, int i){ // remove cofactors j with i|j from profile P (bit j-1)
  uint64_t r=P; for(int j=i;j<=6;j+=i) r&=~(1ULL<<(j-1)); return r; }
uint8_t g(uint64_t B, uint64_t S){
  u128 key = ((u128)S<<64)|B;
  auto it=memo.find(key); if(it!=memo.end()) return it->second;
  uint64_t seen[4]={0,0,0,0};
  for(uint64_t t=B;t;t&=t-1){ int k=__builtin_ctzll(t); int x=base[k];
    uint64_t B2=B&~bmult[k]; uint64_t S2=0;
    for(uint64_t u=S;u;u&=u-1){ int P=__builtin_ctzll(u); uint64_t P2=P; for(int j=x;j<=6;j+=x) P2&=~(1ULL<<(j-1)); S2^=1ULL<<P2; }
    // P never loses cofactor 1 here since x>=2
    uint8_t v=g(B2,S2); seen[v>>6]|=1ULL<<(v&63); }
  for(uint64_t u=S;u;u&=u-1){ int P=__builtin_ctzll(u);
    for(int i=1;i<=6;i++) if(P>>(i-1)&1){ uint64_t P2=profmove(P,i); uint64_t S2=S^(1ULL<<P);
      if(P2) S2^=1ULL<<P2; uint8_t v=g(B,S2); seen[v>>6]|=1ULL<<(v&63);} }
  int m=0; while(seen[m>>6]>>(m&63)&1) m++;
  memo[key]=m; return m;
}
bool isprime(int p){ if(p<2) return 0; for(int d=2;d*d<=p;d++) if(p%d==0) return 0; return 1; }
int main(int argc,char**argv){
  n=atoi(argv[1]);
  for(int x=2;x<=n;x++){ int y=x; for(int p: {2,3,5,7}) while(y%p==0) y/=p; if(y==1){ idx[x]=base.size(); base.push_back(x);} else idx[x]=-1; }
  if(base.size()>64){ fprintf(stderr,"base too big\n"); return 1; }
  for(size_t k=0;k<base.size();k++){ bmult[k]=0; for(size_t l=0;l<base.size();l++) if(base[l]%base[k]==0) bmult[k]|=1ULL<<l; }
  // full state
  uint64_t B=0; for(size_t k=0;k<base.size();k++) B|=1ULL<<k; uint64_t S=0;
  vector<int> primes; for(int p=11;p<=n;p++) if(isprime(p)) primes.push_back(p);
  if(n>=121){ fprintf(stderr,"n too big\n"); return 1; }
  auto profile_of=[&](int p,uint64_t Bm,int removed){ // profile of group p in state after removing multiples of 'removed' (0 none)
    uint64_t P=0; for(int i=1;i*p<=n;i++){ int y=p*i; if(removed && y%removed==0) continue; P|=1ULL<<(i-1);} return P; };
  for(int p:primes){ uint64_t P=profile_of(p,B,0); S^=1ULL<<P; }
  int root=g(B,S);
  printf("%d %d",n,root);
  for(int x=2;x<=n;x++){
    uint64_t B2=B; for(size_t k=0;k<base.size();k++) if(base[k]%x==0) B2&=~(1ULL<<k);
    uint64_t S2=0; for(int p:primes){ uint64_t P=profile_of(p,B,x); if(P) S2^=1ULL<<P; }
    printf(" %d",g(B2,S2)); }
  printf("\n"); fprintf(stderr,"# %d states %zu\n",n,memo.size());
}
