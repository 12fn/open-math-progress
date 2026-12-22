// ext T parents.txt out.txt : all order-(n+1) classes of score<=T having a deletion in parents
#include "ext.hpp"
int main(int c,char**v){ onlyMin=true; int T=atoi(v[1]); auto P=load(v[2]); int n=P[0].n; int need=(n+1-4)*T/(n+1); vector<Sys>Q; int mx=0; for(auto&x:P){int s=score(x);mx=max(mx,s); if(s<=need)Q.push_back(x);} 
 fprintf(stderr,"order %d T %d parents<=%d : %zu of %zu (file max %d)\n",n+1,T,need,Q.size(),P.size(),mx);
 unordered_map<Key,int,KH> all; atomic<long> raw{0};
#pragma omp parallel
 { unordered_map<Key,int,KH> loc; 
#pragma omp for schedule(dynamic,1)
  for(size_t i=0;i<Q.size();i++){ int b=score(Q[i]); extend(Q[i],T-b,[&](const Sys&X,int f){ int d[13]; int s=score(X,d); if(s!=b+f){fprintf(stderr,"MISMATCH\n");abort();} raw++; if(*min_element(d,d+X.n)<b)return; loc[canon(X)]=s; }); }
#pragma omp critical
  for(auto&k:loc)all.insert(k); }
 map<int,long>h; for(auto&k:all)h[k.second]++; printf("order %d cutoff %d raw %ld classes %zu :",n+1,T,(long)raw,all.size()); for(auto&k:h)printf(" %d=%ld",k.first,k.second); puts("");
 ofstream o(v[3]); vector<Key>K; for(auto&k:all)K.push_back(k.first); sort(K.begin(),K.end()); for(auto&k:K)o<<str(unkey(k,n+1))<<"\n"; }
