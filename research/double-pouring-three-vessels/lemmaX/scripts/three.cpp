// three NMIN NMAX STEP AMAX LO HI: for residual n, list a<=AMAX (all a) with count of witnesses (a,P,.) with P/n in [LO,HI]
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
int main(int argc,char**argv){ u64 NMIN=atoll(argv[1]),NMAX=atoll(argv[2]),STEP=atoll(argv[3]); u64 AMAX=atoll(argv[4]); double LO=atof(argv[5]),HI=atof(argv[6]); int all=argc>7?atoi(argv[7]):0;
  for(n=NMIN;n<=NMAX;n+=STEP){ int M=0; while(5*(1ULL<<(M+1))<n)M++; u64 U=1ULL<<M; int flag=0;
    for(int k=2;k<=M-1;k+=4){ u64 m=n-(1ULL<<(M-k)); if(m%(1ULL<<(k+1))==0 && m<6*U) flag=1; }
    if(!flag&&!all) continue; memo.clear(); int e=__builtin_ctzll(n);
    printf("%llu M=%d v2=%d nu=%.4f n%%3=%d |",(unsigned long long)n,M,e,(double)n/U,(int)(n%3));
    for(u64 a=1;a<=AMAX;a++){ int cnt=0; ll first=0,last=0; for(u64 P=(u64)ceil(LO*n);P<=(u64)floor(HI*n);P++){ if(P==a||P+a>=n) continue; if(safe(a,P,n-a-P,M)){ if(!cnt)first=P; last=P; cnt++; } }
      if(cnt) printf(" a%llu:%d(%+lld..%+lld)",(unsigned long long)a,cnt,first-(ll)(n/3),last-(ll)(n/3)); }
    printf("\n"); fflush(stdout); }
  return 0; }
