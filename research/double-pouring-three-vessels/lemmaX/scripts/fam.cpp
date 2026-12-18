// fam n AMAX [PLO PHI] : for each a<=AMAX, list all P (a<P, P<=Q) such that (a,P,n-a-P) is M-safe, M=max{M:5*2^M<n}.
// memoised exact search. Output: "a: P-runs" where runs of constant difference are compressed.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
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
int main(int argc,char**argv){ n=atoll(argv[1]); u64 AMAX=atoll(argv[2]); int M=0; while(5*(1ULL<<(M+1))<n)M++;
  u64 plo=argc>3?atoll(argv[3]):0, phi=argc>4?atoll(argv[4]):n;
  printf("n=%llu M=%d U=%llu n/5=%.1f\n",(unsigned long long)n,M,1ULL<<M,n/5.0);
  for(u64 a=1;a<=AMAX;a++){ vector<u64> ps; for(u64 P=max(a+1,plo);2*P+a<=n&&P<=phi;P++){ if(safe(a,P,n-a-P,M)) ps.push_back(P); }
    if(ps.empty()) continue; printf("a=%llu (n mod a=%llu) cnt=%zu:",(unsigned long long)a,(unsigned long long)(n%a),ps.size());
    for(size_t i=0;i<ps.size();){ size_t j=i; while(j+1<ps.size()&&ps[j+1]-ps[j]==a) j++; if(j>i) printf(" [%llu..%llu r%llu f%.4f-%.4f]",(unsigned long long)ps[i],(unsigned long long)ps[j],(unsigned long long)(ps[i]%a),(double)ps[i]/n,(double)ps[j]/n); else printf(" %llu(r%llu f%.4f)",(unsigned long long)ps[i],(unsigned long long)(ps[i]%a),(double)ps[i]/n); i=j+1; }
    printf("\n"); fflush(stdout); if(memo.size()>60000000) memo.clear(); }
  return 0; }
