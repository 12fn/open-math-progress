#include "common.h"
// all connected graphs with isolation number n/3 at n=3,6,9 by vertex augmentation; bound (3) on each
typedef vector<int> G; string canon(const G&g){int n=g.size();vector<long>c(n);for(int v=0;v<n;v++)c[v]=__builtin_popcount(g[v]);
 for(int r=0;r<3;r++){vector<vector<long>>k(n);for(int v=0;v<n;v++){vector<long>q;for(int u=0;u<n;u++)if(g[v]>>u&1)q.push_back(c[u]);sort(q.begin(),q.end());k[v]={c[v]};k[v].insert(k[v].end(),q.begin(),q.end());}auto s=k;sort(s.begin(),s.end());s.erase(unique(s.begin(),s.end()),s.end());for(int v=0;v<n;v++)c[v]=lower_bound(s.begin(),s.end(),k[v])-s.begin();}
 vector<int>ord(n);iota(ord.begin(),ord.end(),0);sort(ord.begin(),ord.end(),[&](int a,int b){return c[a]<c[b];}); vector<int>slot(n);for(int i=0;i<n;i++)slot[i]=c[ord[i]];
 vector<int>best(n,INT_MAX),cur(n),perm(n);bool have=false; function<void(int,int,bool)>f=[&](int i,int used,bool less){ if(i==n){if(less||!have){best=cur;have=true;}return;}
  for(int v=0;v<n;v++)if(!(used>>v&1)&&c[v]==slot[i]){int row=0;for(int j=0;j<i;j++)if(g[v]>>perm[j]&1)row|=1<<j; if(have&&!less&&row>best[i])continue; bool l=less||(have&&row<best[i]);  perm[i]=v;cur[i]=row; if(!have){f(i+1,used|1<<v,false);}else{ f(i+1,used|1<<v,l);} less=false; if(have){bool eq=true;for(int j=0;j<i;j++)if(cur[j]!=best[j]){eq=false;less=cur[j]<best[j];break;} if(!eq&&!less)return;}
  }}; f(0,0,false); string s(1,char('0'+n)); for(int i=0;i<n;i++){s+=char(best[i]&255);s+=char(best[i]>>8);} return s;}
