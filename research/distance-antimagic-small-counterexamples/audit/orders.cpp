// Referee's program: every graph of order <=11 with different open neighbourhoods is distance antimagic.
// Generation: add a vertex of MINIMUM degree (orders/order11.c: maximum). Canonical form: iterated colour hashing + individualisation, least code.
// Completeness checks: sum of (n!/|Aut|) over representatives = 2^C(n,2); at the last level, sum over pairs (H,S) of
//   (N-1)!/|Aut H| * N / #(min-degree vertices of H+S)  must be 2^C(N,2) (all) and the labelled count of twin-free graphs (twin-free ones).
// Labels: fixed pool of 512 permutations (tables checked against direct sums), then exhaustive search over all permutations.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <unordered_map>
using namespace std; typedef uint64_t u64; typedef unsigned __int128 u128; typedef uint16_t us;
static int n; static us A[12]; static u64 best; static long nb;
static inline u64 mix(u64 x){x^=x>>31;x*=0x7fb5d329728ea185ULL;x^=x>>27;x*=0x81dadef4bc2dd44dULL;x^=x>>33;return x;}
static int ncol(const u64*c){u64 t[12];memcpy(t,c,8*n);sort(t,t+n);return unique(t,t+n)-t;}
static void rec(const u64*c0){
 u64 c[12];memcpy(c,c0,8*n); int k=ncol(c);
 while(k<n){u64 d[12];for(int v=0;v<n;v++){u64 s=0;for(unsigned t=A[v];t;t&=t-1)s+=mix(c[__builtin_ctz(t)]+0x1234567);d[v]=mix(c[v]*3+mix(s));} int q=ncol(d);
   if(q<=k)break; memcpy(c,d,8*n);k=q;}
 if(k==n){int p[12];for(int i=0;i<n;i++)p[i]=i;sort(p,p+n,[&](int a,int b){return c[a]<c[b];});u64 x=0;
   for(int i=1;i<n;i++)for(int j=0;j<i;j++)x=x<<1|(A[p[i]]>>p[j]&1); if(x<best){best=x;nb=1;}else if(x==best)nb++; return;}
 // target cell: the smallest colour value among cells of largest size
 int cnt[12],bi=-1;for(int v=0;v<n;v++){cnt[v]=0;for(int w=0;w<n;w++)cnt[v]+=c[w]==c[v];if(bi<0||cnt[v]>cnt[bi]||(cnt[v]==cnt[bi]&&c[v]<c[bi]))bi=v;}
 u64 cc=c[bi]; unsigned done=0;
 for(int v=0;v<n;v++)if(c[v]==cc){bool tw=false;for(unsigned t=done;t;t&=t-1){int w=__builtin_ctz(t);unsigned m=~(1u<<v|1u<<w);if((A[v]&m)==(A[w]&m)){tw=true;break;}}
   if(tw)continue;done|=1u<<v;u64 d[12];memcpy(d,c,8*n);d[v]=mix(c[v]+0x9999);rec(d);}
}
static long canon(){best=~0ULL;nb=0;u64 c[12]={0};for(int v=0;v<n;v++)c[v]=1;rec(c);
 long f=1;unsigned seen=0;for(int v=0;v<n;v++)if(!(seen>>v&1)){int t=0;for(int w=v;w<n;w++){unsigned m=~(1u<<v|1u<<w);if(w==v||((A[v]&m)==(A[w]&m))){t++;seen|=1u<<w;f*=t;}}}return nb*f;}
// note: "twin" (equal outside the pair) is an equivalence relation, so classes are found from the least member
static void dec(u64 x,int m,us*B){for(int i=0;i<m;i++)B[i]=0;for(int i=m-1;i>=1;i--)for(int j=i-1;j>=0;j--){if(x&1){B[i]|=1<<j;B[j]|=1<<i;}x>>=1;}}
static const int P=512; static uint8_t T[P][2048]; static uint8_t perm[P][12]; static int N; static long fall=0,fallmax=0;
static bool direct(const us*G,const int*l){int seen[80]={0};for(int v=0;v<N;v++){int s=0;for(int w=0;w<N;w++)if(G[v]>>w&1)s+=l[w];if(seen[s]++)return false;}return true;}
static u64 rs=0x243F6A8885A308D3ULL; static unsigned rnd(){rs^=rs<<7;rs^=rs>>9;return rs*0x2545F4914F6CDD1DULL>>33;}
static void pool(int M){N=M;for(int p=0;p<P;p++){int a[12];for(int i=0;i<N;i++)a[i]=i+1;for(int i=N-1;i;i--)swap(a[i],a[rnd()%(i+1)]);bool u[13]={0};for(int i=0;i<N;i++){if(a[i]<1||a[i]>N||u[a[i]])abort();u[a[i]]=1;perm[p][i]=a[i];}
  for(int s=0;s<1<<N;s++){int t=0;for(int i=0;i<N;i++)if(s>>i&1)t+=a[i];T[p][s]=t;}}}
static bool label(const us*G){
 for(int p=0;p<P;p++){u64 lo=0,hi=0;const uint8_t*t=T[p];int v=0;for(;v<N;v++){int s=t[G[v]];u64&w=s<64?lo:hi;u64 b=1ULL<<(s&63);if(w&b)break;w|=b;}if(v==N)return true;}
 fall++; int l[12];for(int i=0;i<N;i++)l[i]=i+1; do{if(direct(G,l))return true;}while(next_permutation(l,l+N)); return false;}
static u64 fac(int k){return k<2?1:k*fac(k-1);}
int main(int c,char**v){int NM=atoi(v[1]); long part=c>2?atol(v[2]):1; setvbuf(stdout,0,_IOLBF,0);
 vector<pair<u64,u64>> cur={{0,1}};
 for(int M=2;M<=NM;M++){ bool last=M==NM&&M==11; unordered_map<u64,u64> mp; if(M==10)mp.reserve(13000000); u64 cand=0,tf=0,am=0; u128 wall=0,wtf=0; const u64 LC=27720; pool(M); u64 gi=0;
  for(auto&pr:cur){ if(last&&part>1&&(gi++%part))continue; us B[12];dec(pr.first,M-1,B);int dg[12],mn=99;for(int i=0;i<M-1;i++){dg[i]=__builtin_popcount(B[i]);mn=min(mn,dg[i]);}
   u64 wt=fac(M-1)/pr.second;
   for(unsigned s=0;s<1u<<(M-1);s++){int d=__builtin_popcount(s);int mu=1;bool ok=true;for(int i=0;i<M-1;i++){int e=dg[i]+(s>>i&1);if(e<d){ok=false;break;}mu+=e==d;}if(!ok)continue;
    cand++; us*G=A;for(int i=0;i<M-1;i++)G[i]=B[i]|((s>>i&1)<<(M-1));G[M-1]=s; u128 w=(u128)wt*M*(LC/mu); wall+=w;
    bool tw=false;for(int i=0;i<M&&!tw;i++)for(int j=0;j<i;j++)if(G[i]==G[j]){tw=true;break;}
    if(M<11){n=M;long a=canon();auto r=mp.emplace(best,a);if(!r.second)continue;}
    if(!tw){tf++;if(M==11)wtf+=w;if(label(G))am++;else{printf("COUNTEREXAMPLE %d:",M);for(int i=0;i<M;i++)printf(" %x",G[i]);puts("");}}
   }}
  printf("order %d: extensions %llu, all-labelled weight/LC %s2^%d",M,(unsigned long long)cand,(wall==(((u128)LC)<<(M*(M-1)/2)))?"== ":"!= ",M*(M-1)/2);
  if(M<11){cur.assign(mp.begin(),mp.end());u128 z=0;for(auto&p:cur){if(fac(M)%p.second){puts("AUT BUG");return 1;}z+=fac(M)/p.second;}printf(", classes %zu, class weights %s",cur.size(),z==((u128)1<<(M*(M-1)/2))?"ok":"BAD");}
  else printf(", twin-free labelled count %llu (remainder %llu)",(unsigned long long)(wtf/LC),(unsigned long long)(wtf%LC));
  printf(", twin-free tested %llu, antimagic %llu, fallbacks %ld\n",(unsigned long long)tf,(unsigned long long)am,fall);
 }}
