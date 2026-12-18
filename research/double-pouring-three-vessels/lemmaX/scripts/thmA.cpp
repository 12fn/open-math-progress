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
int main(int argc,char**argv){ int MMIN=atoi(argv[1]),MMAX=atoi(argv[2]); ll NUMAX=argc>3?atoll(argv[3]):12;
  for(int M=MMIN;M<=MMAX;M++){ ll U=1LL<<M; ll lo=(28*U+4)/5; long tot=0,bad=0,below=0,belowsafe=0;
    for(ll n=lo;n<=NUMAX*U;n++){ memo.clear(); ll P=(5*n)/14; tot++; if(!safe(1,P,n-1-P,M)){ bad++; if(bad<=10) printf("  FAIL n=%lld M=%d\n",n,M);} }
    for(ll n=5*U+1;n<lo;n++){ memo.clear(); ll P=(5*n)/14; below++; if(safe(1,P,n-1-P,M)) belowsafe++; }
    printf("M=%d: n in [%lld,%lld]: tested %ld, unsafe %ld ; (n in (5U,5.6U): %ld tested, %ld safe)\n",M,lo,NUMAX*U,tot,bad,below,belowsafe); fflush(stdout); }
  return 0; }
