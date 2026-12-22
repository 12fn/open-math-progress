// cmp a.txt b.txt [T] : compare two lists as sets of classes using referee canon
#include "sys.hpp"
int main(int c,char**v){ int T=c>3?atoi(v[3]):999; unordered_set<Key,KH> S[2]; long cnt[2]={0,0}; for(int f=0;f<2;f++){ auto L=load(v[1+f]); vector<Key>K(L.size()); vector<char>ok(L.size());
#pragma omp parallel for schedule(dynamic,256)
 for(size_t i=0;i<L.size();i++){ ok[i]=score(L[i])<=T; if(ok[i])K[i]=canon(L[i]); }
 for(size_t i=0;i<L.size();i++)if(ok[i]){cnt[f]++;S[f].insert(K[i]);} }
 long a=0,b=0; for(auto&k:S[0])a+=!S[1].count(k); for(auto&k:S[1])b+=!S[0].count(k); printf("lines %ld/%ld classes %zu/%zu only-first %ld only-second %ld\n",cnt[0],cnt[1],S[0].size(),S[1].size(),a,b); }
