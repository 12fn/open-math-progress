// Independent cdr-sortability counter (audit). Forward moves computed directly
// from pointer occurrences; memoised DFS with cycle detection.
// usage: ./cdr_audit n [swap]   (swap=1 also allows cds, for A260506 cross-check)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <cstring>
using namespace std;
static int n; static int withSwap=0;
static uint64_t fact[13];
static vector<uint8_t> memo; // 2 bits per state: 0 unk,1 inprog,2 yes,3 no
static uint64_t cycleHits=0;
static inline int getm(uint64_t i){return (memo[i>>2]>>((i&3)*2))&3;}
static inline void setm(uint64_t i,int v){int s=(i&3)*2; memo[i>>2]=(memo[i>>2]&~(3<<s))|(v<<s);}
static uint64_t rankw(const int*w){ // w: signed letters, magnitudes 1..n
  int mag[16]; unsigned sg=0;
  for(int i=0;i<n;i++){mag[i]=abs(w[i]); if(w[i]<0) sg|=1u<<i;}
  uint64_t r=0; for(int i=0;i<n;i++){int c=0; for(int j=i+1;j<n;j++) if(mag[j]<mag[i]) c++; r+=c*fact[n-1-i];}
  return (r<<n)|sg; }
// pointer occurrences: for pointer p (1..n-1) list (cut, sign)
static void moves(const int*w, vector<vector<int>>&out){
  out.clear();
  int cut[16][2], sgn[16][2], cnt[16]; memset(cnt,0,sizeof cnt);
  for(int i=0;i<n;i++){int a=w[i], m=abs(a), s=a>0?1:-1;
    // positive m: pointer m-1 on left (cut i), pointer m on right (cut i+1); negative swaps sides
    if(m>=2){int p=m-1; int c= s>0? i : i+1; cut[p][cnt[p]]=c; sgn[p][cnt[p]]=s; cnt[p]++;}
    if(m<=n-1){int p=m; int c= s>0? i+1 : i; cut[p][cnt[p]]=c; sgn[p][cnt[p]]=s; cnt[p]++;}
  }
  for(int p=1;p<n;p++){ if(cnt[p]!=2){fprintf(stderr,"bad\n");exit(1);} 
    if(sgn[p][0]!=sgn[p][1]){ int c1=cut[p][0],c2=cut[p][1]; if(c1>c2){int t=c1;c1=c2;c2=t;}
      if(c1==c2) continue; // empty segment: no-op (cannot happen for opposite signs?)
      vector<int> v(w,w+n); for(int k=0;k<c2-c1;k++) v[c1+k]=-w[c2-1-k]; out.push_back(v);} }
  if(withSwap){ // cds: pointers p<q both same-sign occurrences, interleaved p q p q -> swap blocks between
    for(int p=1;p<n;p++) for(int q=1;q<n;q++) if(p!=q && sgn[p][0]==sgn[p][1] && sgn[q][0]==sgn[q][1]){
      int a1=min(cut[p][0],cut[p][1]),a2=max(cut[p][0],cut[p][1]),b1=min(cut[q][0],cut[q][1]),b2=max(cut[q][0],cut[q][1]);
      if(a1<b1 && b1<a2 && a2<b2){ // segments X=[a1,b1),Y=[b1,a2)?? swap [a1,b1) and [b1? ] -> standard: w = L [a1..b1) [b1..a2) [a2..b2) R ; swap first and third? 
        // cds swaps the two blocks w[a1..b1) and w[a2..b2)?? We use ciliate ld/hd convention: swap blocks between the p-pair and q-pair: blocks [a1,b1) and [a2,b2)? 
        vector<int> v; for(int k=0;k<a1;k++) v.push_back(w[k]);
        for(int k=a2;k<b2;k++) v.push_back(w[k]); for(int k=b1;k<a2;k++) v.push_back(w[k]); for(int k=a1;k<b1;k++) v.push_back(w[k]); for(int k=b2;k<n;k++) v.push_back(w[k]);
        out.push_back(v);} } }
}
static bool isId(const int*w){for(int i=0;i<n;i++) if(w[i]!=i+1) return false; return true;}
static int solve(const vector<int>&w){
  uint64_t r=rankw(w.data()); int m=getm(r);
  if(m==2) return 1; if(m==3) return 0; if(m==1){cycleHits++; return 0;}
  if(isId(w.data())){setm(r,2);return 1;}
  setm(r,1); vector<vector<int>> mv; moves(w.data(),mv);
  for(auto&v:mv) if(solve(v)){setm(r,2);return 1;}
  setm(r,3); return 0; }
int main(int argc,char**argv){ n=atoi(argv[1]); if(argc>2) withSwap=atoi(argv[2]);
  fact[0]=1; for(int i=1;i<13;i++) fact[i]=fact[i-1]*i;
  uint64_t N=fact[n]<<n; memo.assign((N+3)/4,0);
  // enumerate all signed perms via unranking
  uint64_t yes=0; vector<int> w(n);
  for(uint64_t pr=0;pr<fact[n];pr++){ int avail[16]; for(int i=0;i<n;i++) avail[i]=i+1; int na=n; uint64_t x=pr; int mag[16];
    for(int i=0;i<n;i++){uint64_t f=fact[n-1-i]; int c=x/f; x%=f; mag[i]=avail[c]; for(int j=c;j<na-1;j++) avail[j]=avail[j+1]; na--;}
    for(unsigned s=0;s<(1u<<n);s++){ for(int i=0;i<n;i++) w[i]=(s>>i&1)?-mag[i]:mag[i]; yes+=solve(w);} }
  printf("n=%d swap=%d sortable=%llu of %llu cycleHits=%llu\n",n,withSwap,(unsigned long long)yes,(unsigned long long)N,(unsigned long long)cycleHits);
}
