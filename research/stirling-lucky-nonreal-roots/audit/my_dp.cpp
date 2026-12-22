// referee: insertion DP on truncated spill sets; polynomial in q kept exactly in u128. Written from the definition.
#include <cstdio>
#include <vector>
#include <unordered_map>
#include <algorithm>
#include <cstdint>
#include <cstdlib>
using namespace std; typedef unsigned __int128 u; typedef uint64_t M;
static void pr(u x){char b[64];int i=63;b[i]=0;if(!x)b[--i]='0';while(x){b[--i]='0'+(int)(x%10);x/=10;}printf("%s",b+i);}
int main(int c,char**v){int N=atoi(v[1]);
 // state: bit p set = letter p+1 (arrival p+1) is a spill; keep lowest N-s set bits
 unordered_map<M,int> id; vector<M> st{0}; vector<u> val{1}; // width s+1 at step s (index=#lucky)
 for(int s=1;s<=N;s++){ int r=N-s; id.clear(); vector<M> ns; vector<u> nv; id.reserve(st.size()*3);
  for(size_t x=0;x<st.size();x++){ M m=st[x];
   for(int j=0;j<2*s-1;j++){ M lo=m&((M(1)<<j)-1), hi=m>>j; M k=lo|(M(3)<<j)|(hi<<(j+2)); 
     bool luck=(lo==0); k&=k-1; 
     // truncate to r lowest bits
     if(__builtin_popcountll(k)>r){M t=0,y=k;for(int e=0;e<r;e++){M b=y&-y;t|=b;y^=b;}k=t;}
     auto it=id.find(k);int q; if(it==id.end()){q=ns.size();id.emplace(k,q);ns.push_back(k);nv.resize(nv.size()+s+1,0);}else q=it->second;
     for(int e=0;e<s;e++) nv[(size_t)q*(s+1)+e+luck]+=val[x*s+e]; } }
  st.swap(ns); val.swap(nv); fprintf(stderr,"%d:%zu ",s,st.size()); }
 fprintf(stderr,"\n"); if(st.size()!=1){puts("BAD");return 1;}
 printf("%d",N);for(int e=0;e<=N;e++){printf(" ");pr(val[e]);}puts("");}
