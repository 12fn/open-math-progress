// cdiv a MMIN MMAX [W]: for all n in (5U,6.25U) with a|n: candidates P0 in (2n/5 - a*W, 2n/5 + a*(W-1)], a !| P0. report #n with no safe candidate, and distribution of #safe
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
int main(int argc,char**argv){ ll a=atoll(argv[1]); int MMIN=atoi(argv[2]),MMAX=atoi(argv[3]); int W=argc>4?atoi(argv[4]):1; int verbose=argc>5?atoi(argv[5]):0;
  for(int M=MMIN;M<=MMAX;M++){ ll U=1LL<<M; long tot=0,none=0,allok=0;
    for(ll n=5*U+1;4*n<25*U;n++){ if(n%a) continue; memo.clear(); tot++; ll top=(2*n)/5; int cnt=0,cand=0; if(verbose) printf("n=%lld nu=%.3f v2=%d:",n,(double)n/U,__builtin_ctzll(n));
      for(ll P=top+a*(W-1);P>top-a*W;P--){ if(P%a==0) continue; cand++; if(safe(a,P,n-a-P,M)){ cnt++; if(verbose) printf(" %lld",P-top);} }
      if(verbose) printf("\n"); if(!cnt){ none++; if(none<=5&&!verbose) printf("  a=%lld NONE n=%lld M=%d nu=%.3f v2=%d\n",a,n,M,(double)n/U,__builtin_ctzll(n)); } if(cnt==cand) allok++; }
    printf("a=%lld M=%d: n with a|n in (5U,6.25U): %ld ; no safe candidate: %ld ; all candidates safe: %ld\n",a,M,tot,none,allok); fflush(stdout); }
  return 0; }
