// Audit solver 3 (own code): dense table over (down-sets of the 7-smooth base of B_N) x (profile words).
// Profile word: 64-bit set of odd-multiplicity profile codes for prime groups p>=11 (code = cofactor set, bit i-1);
// code 1 = isolated prime, carried as an xor-1 flip (adding *1). Pair cancellation = order automorphism lemma.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <vector>
#include <map>
#include <array>
#include <algorithm>
using namespace std;
int N; vector<int> E; vector<uint64_t> bm; // base elements, base multiple masks
vector<uint64_t> rows; vector<vector<pair<int,int>>> bmv; // base moves (k, dest row)
map<uint64_t,int> widx; vector<uint64_t> words; vector<vector<pair<int,int>>> loc; vector<array<int,2>> btr[7]; // btr[d][w]={w2,flip}
bool isprime(int p){ if(p<2) return 0; for(int d=2;d*d<=p;d++) if(p%d==0) return 0; return 1; }
static inline int filt(int P,int d){ for(int j=d;j<=6;j+=d) P&=~(1<<(j-1)); return P; }
pair<uint64_t,int> norm(const vector<int>& codes){ uint64_t w=0; int f=0; for(int c:codes){ if(c==0) continue; if(c==1) f^=1; else w^=1ULL<<c; } return {w,f}; }
vector<int> codes_of(uint64_t w){ vector<int> c; for(uint64_t t=w;t;t&=t-1) c.push_back(__builtin_ctzll(t)); return c; }
int visit(uint64_t w){ // postorder: local children indexed first
  auto it=widx.find(w); if(it!=widx.end()){ if(it->second<0){fprintf(stderr,"cycle\n"); exit(4);} return it->second; }
  widx[w]=-1; vector<pair<int,int>> L; auto cs=codes_of(w);
  for(int P:cs) for(int i=1;i<=6;i++) if(P>>(i-1)&1){ int P2=P; for(int j=i;j<=6;j+=i) P2&=~(1<<(j-1));
      uint64_t w2=w^(1ULL<<P); int f=0; if(P2==1) f=1; else if(P2) w2^=1ULL<<P2; L.push_back({visit(w2),f}); }
  int id=words.size(); widx[w]=id; words.push_back(w); loc.push_back(L); return id; }
int main(int argc,char**argv){
  N=atoi(argv[1]);
  for(int x=2;x<=N;x++){ int y=x; for(int p:{2,3,5,7}) while(y%p==0) y/=p; if(y==1) E.push_back(x); }
  int K=E.size(); bm.resize(K); for(int k=0;k<K;k++){ bm[k]=0; for(int l=0;l<K;l++) if(E[l]%E[k]==0) bm[k]|=1ULL<<l; }
  // enumerate down-sets
  vector<uint64_t> dv(K,0); for(int k=0;k<K;k++) for(int l=0;l<K;l++) if(l!=k && E[k]%E[l]==0) dv[k]|=1ULL<<l;
  vector<uint64_t> st={0}; for(int k=0;k<K;k++){ size_t m=st.size(); for(size_t i=0;i<m;i++) if((st[i]&dv[k])==dv[k]) st.push_back(st[i]|1ULL<<k); }
  rows=st; sort(rows.begin(),rows.end()); size_t B=rows.size(); fprintf(stderr,"base %d elts, %zu down-sets\n",K,B);
  bmv.resize(B); for(size_t b=0;b<B;b++) for(uint64_t t=rows[b];t;t&=t-1){ int k=__builtin_ctzll(t); uint64_t m2=rows[b]&~bm[k];
      int d=lower_bound(rows.begin(),rows.end(),m2)-rows.begin(); if(rows[d]!=m2||d>=(int)b){fprintf(stderr,"bad\n");return 5;} bmv[b].push_back({k,d}); }
  // queries
  vector<int> primes; for(int p=11;p<=N;p++) if(isprime(p)) primes.push_back(p);
  struct Q{int n,x; uint64_t base; uint64_t w; int f;}; vector<Q> qs;
  for(int n=1;n<=N;n++) for(int x=0;x<=n;x++){ if(x==1) continue; if(n==1&&x>0) continue;
    uint64_t bs=0; for(int k=0;k<K;k++) if(E[k]<=n && !(x && E[k]%x==0)) bs|=1ULL<<k;
    vector<int> cs; for(int p:primes) if(p<=n){ int P=0; for(int i=1;p*i<=n;i++) if(!(x && (p*i)%x==0)) P|=1<<(i-1); cs.push_back(P);} 
    auto nw=norm(cs); qs.push_back({n,x,bs,nw.first,nw.second}); }
  // word closure: local moves via visit(); base filters d=2..6
  vector<uint64_t> todo; for(auto&q:qs) todo.push_back(q.w);
  for(size_t i=0;i<todo.size();i++){ uint64_t w=todo[i]; if(widx.count(w)) continue; visit(w);
    // also enqueue filter images of all words seen so far (closure loop below)
  }
  bool grew=true; while(grew){ grew=false; size_t W=words.size(); for(size_t i=0;i<W;i++) for(int d=2;d<=6;d++){ vector<int> cs; for(int P:codes_of(words[i])) cs.push_back(filt(P,d)); auto nw=norm(cs); if(!widx.count(nw.first)){ visit(nw.first); grew=true; } } }
  size_t W=words.size(); for(int d=2;d<=6;d++){ btr[d].resize(W); for(size_t i=0;i<W;i++){ vector<int> cs; for(int P:codes_of(words[i])) cs.push_back(filt(P,d)); auto nw=norm(cs); btr[d][i]={widx[nw.first],nw.second}; } }
  fprintf(stderr,"words %zu, cells %zu\n",W,B*W);
  uint8_t* V=(uint8_t*)malloc(B*W); if(!V){fprintf(stderr,"oom\n");return 6;}
  for(size_t b=0;b<B;b++){ uint8_t* row=V+b*W; for(size_t w=0;w<W;w++){ uint64_t m[2]={0,0};
      for(auto&kd:bmv[b]){ int x=E[kd.first]; int v; if(x<=6){ auto t=btr[x][w]; v=V[(size_t)kd.second*W+t[0]]^t[1]; } else v=V[(size_t)kd.second*W+w]; m[v>>6]|=1ULL<<(v&63); }
      for(auto&lf:loc[w]){ int v=row[lf.first]^lf.second; m[v>>6]|=1ULL<<(v&63); }
      int g=0; while(m[g>>6]>>(g&63)&1) g++; if(g>255){fprintf(stderr,"ovf\n");return 7;} row[w]=g; } }
  // output rows in openings.txt format
  int cur=-1; for(auto&q:qs){ int b=lower_bound(rows.begin(),rows.end(),q.base)-rows.begin(); int v=V[(size_t)b*W+widx[q.w]]^q.f;
    if(q.x==0){ if(cur>=0) printf("\n"); printf("%d %d",q.n,v); cur=q.n; } else printf(" %d",v); }
  printf("\n"); return 0; }
