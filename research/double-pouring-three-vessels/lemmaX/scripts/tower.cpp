// tower NMIN NMAX STEP : for residual n (v2=e), for i in {e-2,e-1,e}: list odd P near 2m'/5 and 3m'/5 (m'=n/2^i), |P-target|<=W, with (2^i,P,n-2^i-P) M-safe
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <unordered_map>
#include <algorithm>
#include <cmath>
using namespace std; typedef uint64_t u64; typedef long long ll;
static u64 n; static unordered_map<u64,uint16_t> memo;
static inline void srt(u64&a,u64&b,u64&c){ if(a>b)swap(a,b); if(b>c)swap(b,c); if(a>b)swap(a,b); }
static bool safe(u64 a,u64 b,u64 c,int D){ srt(a,b,c); if(a==0||a==b||b==c) return false; if(D<=0) return true;
  u64 key=(a<<32)|b; auto it=memo.find(key); int lo=0,hi=255;
  if(it!=memo.end()){ lo=it->second&255; hi=it->second>>8; if(D<=lo) return true; if(D>=hi) return false; }
  bool ok = safe(a,2*b,c-b,D-1) && safe(2*a,b-a,c,D-1) && safe(2*a,b,c-a,D-1);
  if(ok){ if(D>lo)lo=D; } else { if(D<hi)hi=D; }
  memo[key]=(uint16_t)(lo|(hi<<8)); return ok; }
int main(int argc,char**argv){ u64 NMIN=atoll(argv[1]),NMAX=atoll(argv[2]),STEP=atoll(argv[3]); int W=argc>4?atoi(argv[4]):10;
  for(n=NMIN;n<=NMAX;n+=STEP){ int M=0; while(5*(1ULL<<(M+1))<n)M++; u64 U=1ULL<<M; int flag=0;
    for(int k=2;k<=M-1;k+=4){ u64 m=n-(1ULL<<(M-k)); if(m%(1ULL<<(k+1))==0 && m<6*U) flag=1; }
    if(!flag) continue; memo.clear(); int e=__builtin_ctzll(n);
    printf("%llu M=%d v2=%d nu=%.4f |",(unsigned long long)n,M,e,(double)n/U);
    for(int i=max(0,e-2);i<=e;i++){ u64 mp=n>>i; u64 a=1ULL<<i; for(int t=2;t<=3;t++){ printf(" i%d/%d:",i,t); double tg=t*(double)mp/5.0;
        for(ll P=(ll)floor(tg)-W;P<=(ll)floor(tg)+W+1;P++){ if(P<=0||!(P&1)) continue; if((u64)P+a>=n) continue; if(safe(a,P,n-a-P,M)) printf("%+.1f ",P-tg); } } }
    printf("\n"); fflush(stdout); }
  return 0; }
