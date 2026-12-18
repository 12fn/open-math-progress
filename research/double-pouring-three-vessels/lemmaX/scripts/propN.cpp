// thmA MMIN MMAX [NUMAX]: exhaustively test v(n)=(1,floor(5n/14),n-1-floor(5n/14)) is M-safe for ALL n with ceil(5.6*2^M) <= n <= NUMAX*2^M (default 12)
// for each M separately (so n > 10U is tested against smaller-than-maximal M as well). Also reports the n in (5U,5.6U) where v(n) is safe/unsafe.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <unordered_map>
#include <algorithm>
using namespace std; typedef uint64_t u64; typedef long long ll;
static unordered_map<u64,uint16_t> memo;
static inline void srt(u64&a,u64&b,u64&c){ if(a>b)swap(a,b); if(b>c)swap(b,c); if(a>b)swap(a,b); }
static bool safe(u64 a,u64 b,u64 c,int D){ srt(a,b,c); if(a==0||a==b||b==c) return false; if(D<=0) return true;
  u64 key=(a<<32)|b; auto it=memo.find(key); int lo=0,hi=255;
  if(it!=memo.end()){ lo=it->second&255; hi=it->second>>8; if(D<=lo) return true; if(D>=hi) return false; }
  bool ok = safe(a,2*b,c-b,D-1) && safe(2*a,b-a,c,D-1) && safe(2*a,b,c-a,D-1);
  if(ok){ if(D>lo)lo=D; } else { if(D<hi)hi=D; }
  memo[key]=(uint16_t)(lo|(hi<<8)); return ok; }
// propN MMAX: check Proposition N: (1,P,Q), 1<=P<=Q, sum n in [3, 8U]: if P < 2^(M+1), or (n even and Q-P <= 2^M - 1), then not M-safe.
int main(int argc,char**argv){ int MMAX=atoi(argv[1]);
  for(int M=0;M<=MMAX;M++){ ll U=1LL<<M; long tested=0,viol=0;
    for(ll n=3;n<=8*U;n++){ memo.clear(); for(ll P=1;2*P+1<=n;P++){ ll Q=n-1-P; bool hyp = (P<2*U) || (n%2==0 && Q-P<=U-1); if(!hyp) continue; tested++; if(safe(1,P,Q,M)){ viol++; if(viol<10) printf("VIOL M=%d n=%lld P=%lld\n",M,n,P);} } }
    printf("M=%d: %ld states satisfying the hypothesis, %ld of them M-safe (must be 0)\n",M,tested,viol); }
  return 0; }
