// fam2 n AMAX : compact: per a (odd part shown), count of M-safe (a,P,.), residues of P mod a with counts and fraction range
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <map>
#include <unordered_map>
#include <algorithm>
using namespace std; typedef uint64_t u64;
static u64 n; static unordered_map<u64,uint16_t> memo;
static inline void srt(u64&a,u64&b,u64&c){ if(a>b)swap(a,b); if(b>c)swap(b,c); if(a>b)swap(a,b); }
static bool safe(u64 a,u64 b,u64 c,int D){ srt(a,b,c); if(a==0||a==b||b==c) return false; if(D<=0) return true;
  u64 key=(a<<32)|b; auto it=memo.find(key); int lo=0,hi=255;
  if(it!=memo.end()){ lo=it->second&255; hi=it->second>>8; if(D<=lo) return true; if(D>=hi) return false; }
  bool ok = safe(a,2*b,c-b,D-1) && safe(2*a,b-a,c,D-1) && safe(2*a,b,c-a,D-1);
  if(ok){ if(D>lo)lo=D; } else { if(D<hi)hi=D; }
  memo[key]=(uint16_t)(lo|(hi<<8)); return ok; }
int main(int argc,char**argv){ n=atoll(argv[1]); u64 AMAX=atoll(argv[2]); int odd=argc>3?atoi(argv[3]):1; int M=0; while(5*(1ULL<<(M+1))<n)M++;
  printf("n=%llu M=%d U=%llu nu=%.4f v2=%d\n",(unsigned long long)n,M,1ULL<<M,(double)n/(1ULL<<M),__builtin_ctzll(n));
  for(u64 a=1;a<=AMAX;a+=(odd?2:1)){ map<u64,vector<u64>> res; size_t cnt=0; for(u64 P=1;P<n-a;P++){ if(P==a) continue; u64 Q=n-a-P; if(Q<P) break; if(safe(a,P,Q,M)){ res[P%a].push_back(P); cnt++; } }
    if(!cnt) continue; printf("a=%llu n%%a=%llu cnt=%zu:",(unsigned long long)a,(unsigned long long)(n%a),cnt);
    for(auto&kv:res) printf(" r%llu x%zu (%.4f-%.4f)",(unsigned long long)kv.first,kv.second.size(),(double)kv.second.front()/n,(double)kv.second.back()/n);
    printf("\n"); fflush(stdout); if(memo.size()>80000000) memo.clear(); }
  return 0; }
