// wa NMIN NMAX STEP AMAX : for residual n, list (a,tau,t) with (a, (tau*n - a*t)/5, rest) M-safe, |t|<=TR
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <unordered_map>
#include <algorithm>
using namespace std; typedef uint64_t u64; typedef long long ll;
static u64 n; static unordered_map<u64,uint16_t> memo;
static inline void srt(u64&a,u64&b,u64&c){ if(a>b)swap(a,b); if(b>c)swap(b,c); if(a>b)swap(a,b); }
static bool safe(u64 a,u64 b,u64 c,int D){ srt(a,b,c); if(a==0||a==b||b==c) return false; if(D<=0) return true;
  u64 key=(a<<32)|b; auto it=memo.find(key); int lo=0,hi=255;
  if(it!=memo.end()){ lo=it->second&255; hi=it->second>>8; if(D<=lo) return true; if(D>=hi) return false; }
  bool ok = safe(a,2*b,c-b,D-1) && safe(2*a,b-a,c,D-1) && safe(2*a,b,c-a,D-1);
  if(ok){ if(D>lo)lo=D; } else { if(D<hi)hi=D; }
  memo[key]=(uint16_t)(lo|(hi<<8)); return ok; }
int main(int argc,char**argv){ u64 NMIN=atoll(argv[1]),NMAX=atoll(argv[2]),STEP=atoll(argv[3]); ll AMAX=atoll(argv[4]); int TR=argc>5?atoi(argv[5]):12;
  for(n=NMIN;n<=NMAX;n+=STEP){ int M=0; while(5*(1ULL<<(M+1))<n)M++; u64 U=1ULL<<M; int flag=0;
    for(int k=2;k<=M-1;k+=4){ u64 m=n-(1ULL<<(M-k)); if(m%(1ULL<<(k+1))==0 && m<6*U) flag=1; }
    if(!flag) continue; memo.clear();
    printf("n=%llu M=%d v2=%d nu=%.3f:",(unsigned long long)n,M,__builtin_ctzll(n),(double)n/U);
    for(ll a=1;a<=AMAX;a+=2){ if(a%5==0) continue; for(int tau=1;tau<=2;tau++){ int any=0;
      for(ll t=-TR;t<=TR;t++){ ll num=tau*(ll)n-a*t; if(num%5) continue; ll P=num/5; if(P<=0||P>=(ll)n-a) continue;
        if(safe(a,P,n-a-P,M)){ if(!any){printf(" a%lld/%d[",a,tau);any=1;} printf("%lld ",t);} }
      if(any) printf("]"); } }
    printf("\n"); fflush(stdout); }
  return 0; }
