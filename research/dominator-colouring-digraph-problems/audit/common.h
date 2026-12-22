#include <bits/stdc++.h>
using namespace std; typedef unsigned u32; typedef unsigned char u8;
// partitions of [n] as block masks, sorted by number of blocks
inline vector<vector<int>> parts(int n){ vector<vector<int>> R; vector<int> b;
 function<void(int)> f=[&](int v){ if(v==n){R.push_back(b);return;}
  for(size_t i=0;i<b.size();i++){b[i]|=1<<v;f(v+1);b[i]&=~(1<<v);} b.push_back(1<<v);f(v+1);b.pop_back();};
 f(0); stable_sort(R.begin(),R.end(),[](auto&a,auto&b){return a.size()<b.size();}); return R;}
// raw definition: proper, every vertex of positive outdegree contains a whole block in its out-set
inline int rawc(int n,const int*out,const vector<vector<int>>&P){ for(auto&p:P){ bool ok=true;
  for(int v=0;v<n&&ok;v++){ int own=0; bool see=!out[v]; for(int B:p){ if(B>>v&1)own=B; else if(!(B&~out[v]))see=true;} if((own&out[v])||!see)ok=false;}
  if(ok)return p.size();} return -1;}
inline int chrom(int n,const int*N,const vector<vector<int>>&P){ for(auto&p:P){bool ok=true;for(int B:p)for(int v=0;v<n;v++)if((B>>v&1)&&(N[v]&B))ok=false; if(ok)return p.size();}return -1;}
inline int iota_(int n,const int*N){ int best=99; for(int S=0;S<1<<n;S++){int k=__builtin_popcount(S); if(k>=best)continue; int C=S; for(int v=0;v<n;v++)if(S>>v&1)C|=N[v]; bool ok=true; for(int v=0;v<n;v++)if(!(C>>v&1)&&(N[v]&~C))ok=false; if(ok)best=k;} return best;}
// min over orientations: each vertex is a sink or picks a class inside its nbhd; clash = mutual forcing or two adjacent sinks
inline bool msolve(int n,const int*N,const vector<int>&p){ int ch[16];
 function<bool(int)> f=[&](int v){ if(v==n)return true;
  auto okk=[&](){for(int u=0;u<v;u++)if(N[v]>>u&1){ if(!ch[u]&&!ch[v])return false; if((ch[u]>>v&1)&&(ch[v]>>u&1))return false;}return true;};
  for(int B:p)if(!(B&~N[v])){ch[v]=B;if(okk()&&f(v+1))return true;}
  ch[v]=0; return okk()&&f(v+1);}; return f(0);}
inline int mfast(int n,const int*N,const vector<vector<int>>&P){ for(auto&p:P){bool ok=true;for(int B:p)for(int v=0;v<n&&ok;v++)if((B>>v&1)&&(N[v]&B))ok=false; if(ok&&msolve(n,N,p))return p.size();}return -1;}
