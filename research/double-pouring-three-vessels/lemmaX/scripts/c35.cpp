// c35 MMIN MMAX : test candidate theorems for a | n.
// C3: 3|n, 5U<n: P0 in (2n/5-3,2n/5], P0 !=0, P0 != n/3-2^(M-1) mod 3 -> (3,P0,.) M-safe ? (M = max with 5*2^M<n)
// C5: 5|n: P0 in (2n/5-5,2n/5], 5 !| P0 -> safe?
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
int main(int argc,char**argv){ int MMIN=atoi(argv[1]),MMAX=atoi(argv[2]);
  for(int M=MMIN;M<=MMAX;M++){ ll U=1LL<<M; long t3=0,b3=0,x3=0,bx3=0,t5=0,b5=0;
    for(ll n=5*U+1;n<=10*U;n++){ memo.clear();
      if(n%3==0){ ll top=(2*n)/5; ll forb=((n/3-(U/2))%3+3)%3; for(ll P=top;P>top-3;P--){ if(5*P<=2*n-15) continue; if(P%3==0) continue; bool ok=safe(3,P,n-3-P,M);
          if(P%3!=forb||n>=6*U){ t3++; if(!ok){ b3++; if(b3<=10) printf("  C3 FAIL n=%lld M=%d P=%lld\n",n,M,P);} } else { x3++; if(!ok) bx3++; } } }
      if(n%5==0){ ll top=(2*n)/5; for(ll P=top;P>top-5;P--){ if(P%5==0) continue; t5++; bool ok=safe(5,P,n-5-P,M); if(!ok){ b5++; if(b5<=10) printf("  C5 FAIL n=%lld M=%d P=%lld (P-top=%lld) nu=%.3f\n",n,M,P,P-top,(double)n/U);} } } }
    printf("M=%d: C3 tested %ld fail %ld (excluded class: %ld, of which unsafe %ld); C5 tested %ld fail %ld\n",M,t3,b3,x3,bx3,t5,b5); fflush(stdout); }
  return 0; }
