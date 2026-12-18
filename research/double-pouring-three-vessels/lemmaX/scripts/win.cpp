// win n a : print maximal "dense" windows of P (same residue class mod a) with (a,P,n-a-P) M-safe: per residue, clusters separated by gaps > G*a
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
int main(int argc,char**argv){ n=atoll(argv[1]); u64 a=atoll(argv[2]); int G=argc>3?atoi(argv[3]):20; int M=0; while(5*(1ULL<<(M+1))<n)M++; double U=(double)(1ULL<<M);
  map<u64,vector<u64>> res; for(u64 P=1;P<n-a;P++){ if(P==a) continue; if(safe(a,P,n-a-P,M)) res[P%a].push_back(P); }
  printf("n=%llu M=%d nu=%.4f v2=%d a=%llu n%%a=%llu\n",(unsigned long long)n,M,n/U,__builtin_ctzll(n),(unsigned long long)a,(unsigned long long)(n%a));
  for(auto&kv:res){ auto&v=kv.second; size_t i=0; while(i<v.size()){ size_t j=i; while(j+1<v.size()&&v[j+1]-v[j]<=G*a) j++;
      double full=(double)(v[j]-v[i])/a+1; printf("  r%llu: [%llu..%llu] f=[%.4f,%.4f] cnt=%zu density=%.2f  (P/U: %.4f..%.4f)\n",(unsigned long long)kv.first,(unsigned long long)v[i],(unsigned long long)v[j],(double)v[i]/n,(double)v[j]/n,j-i+1,(j-i+1)/full,v[i]/U,v[j]/U); i=j+1; } }
  return 0; }
