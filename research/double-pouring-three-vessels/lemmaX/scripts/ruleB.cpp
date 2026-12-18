// ruleB MMIN MMAX : for all n = 8 mod 16 in (5U,6.25U): P = odd integer with -1 <= 3n/10 - P < 1  i.e. 3n-10 < 10P <= 3n+10; test (2,P,n-2-P) M-safe.
// also reports for each n the set of eps=3n/10-P (odd P within +-W) that are safe: min and max safe eps, and whether safe set is an interval of odd P.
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
int main(int argc,char**argv){ int MMIN=atoi(argv[1]),MMAX=atoi(argv[2]); int verbose=argc>3?atoi(argv[3]):0;
  for(int M=MMIN;M<=MMAX;M++){ u64 U=1ULL<<M; long tot=0,bad=0;
    for(u64 n=5*U+1;4*n<25*U;n++){ if(n%16!=8) continue; memo.clear(); tot++;
      ll P=(3*(ll)n+10)/10; if(!(P&1)) P--; // largest odd P with 10P<=3n+10
      bool ok=safe(2,P,n-2-P,M); if(!ok){ bad++; if(bad<=20) printf("  FAIL n=%llu M=%d P=%lld eps=%.1f\n",(unsigned long long)n,M,P,0.3*n-P); }
      if(verbose){ printf("n=%llu nu=%.4f:",(unsigned long long)n,(double)n/U); for(ll Pp=P-12;Pp<=P+40;Pp+=2) if(safe(2,Pp,n-2-Pp,M)) printf(" %.1f",0.3*n-Pp); printf("  [lim %.1f]\n",-(0.2*n-U)); }
    }
    printf("M=%d: n=8 mod 16 in (5U,6.25U): %ld tested, rule fails %ld\n",M,tot,bad); fflush(stdout); }
  return 0; }
