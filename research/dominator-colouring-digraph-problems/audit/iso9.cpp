#include "common.h"
// all connected graphs with isolation number n/3 at n=3,6,9 by vertex augmentation; bound (3) on each
typedef vector<int> G; string canon(const G&g){int n=g.size();vector<long>c(n);for(int v=0;v<n;v++)c[v]=__builtin_popcount(g[v]);
 for(int r=0;r<3;r++){vector<vector<long>>k(n);for(int v=0;v<n;v++){vector<long>q;for(int u=0;u<n;u++)if(g[v]>>u&1)q.push_back(c[u]);sort(q.begin(),q.end());k[v]={c[v]};k[v].insert(k[v].end(),q.begin(),q.end());}auto s=k;sort(s.begin(),s.end());s.erase(unique(s.begin(),s.end()),s.end());for(int v=0;v<n;v++)c[v]=lower_bound(s.begin(),s.end(),k[v])-s.begin();}
 vector<int>ord(n);iota(ord.begin(),ord.end(),0);sort(ord.begin(),ord.end(),[&](int a,int b){return c[a]<c[b];}); vector<int>slot(n);for(int i=0;i<n;i++)slot[i]=c[ord[i]];
 vector<int>best(n,INT_MAX),cur(n),perm(n);bool have=false; function<void(int,int,bool)>f=[&](int i,int used,bool less){ if(i==n){if(less||!have){best=cur;have=true;}return;}
  for(int v=0;v<n;v++)if(!(used>>v&1)&&c[v]==slot[i]){int row=0;for(int j=0;j<i;j++)if(g[v]>>perm[j]&1)row|=1<<j; if(have&&!less&&row>best[i])continue; bool l=less||(have&&row<best[i]);  perm[i]=v;cur[i]=row; if(!have){f(i+1,used|1<<v,false);}else{ f(i+1,used|1<<v,l);} less=false; if(have){bool eq=true;for(int j=0;j<i;j++)if(cur[j]!=best[j]){eq=false;less=cur[j]<best[j];break;} if(!eq&&!less)return;}
  }}; f(0,0,false); string s(1,char('0'+n)); for(int i=0;i<n;i++){s+=char(best[i]&255);s+=char(best[i]>>8);} return s;}
int main(){ map<string,G>L; L[canon({0})]={0}; vector<vector<vector<int>>>PP(10); for(int n=1;n<=9;n++)PP[n]=parts(n);
 for(int n=2;n<=9;n++){ map<string,G>M;long cand=0; for(auto&kv:L){G&h=kv.second; if(n==9){if(iota_(8,h.data())<2)continue;} for(int s=1;s<1<<(n-1);s++){G g=h;g.push_back(s);for(int v=0;v<n-1;v++)if(s>>v&1)g[v]|=1<<(n-1); if(n==9&&iota_(9,g.data())<3)continue;cand++; M.emplace(canon(g),g);}}
  L=M; long eq=0,bad=0; map<int,int>hist; if(n%3==0)for(auto&kv:L){G&g=kv.second;if(iota_(n,g.data())==n/3){eq++;int m=mfast(n,g.data(),PP[n]),c=chrom(n,g.data(),PP[n]);hist[m-c]++;if(m-c>n/3-1)bad++; if(n==9){int e=0;for(int x:g)e+=__builtin_popcount(x);printf("  e=%d m=%d chi=%d adj",e/2,m,c);for(int x:g)printf(" %x",x);puts("");}}}
  printf("n=%d classes(%s) %zu  iota=n/3: %ld  violations(3): %ld;",n,n==9?"iota=3 only":"all connected",L.size(),eq,bad);for(auto&h:hist)printf(" m-chi=%d x%d",h.first,h.second);puts("");fflush(stdout);}
}
