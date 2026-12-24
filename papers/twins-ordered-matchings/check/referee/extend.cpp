// Words without twins of size k: r k N cap. Extension: every r-uniform word with t<=k on n letters restricts to one with t<=k on n-1.
#include <bits/stdc++.h>
using namespace std; typedef vector<signed char> W; int R;
static W canon(const W&w){ signed char m[32]; memset(m,-1,32); int c=0; W o(w); for(auto&x:o){ if(m[x]<0)m[x]=c++; x=m[x];} return o;}
int n; // pair pattern with orientation: pat[a][b] bitmask of word restricted to a,b (a=1)
static int pat[20][20];
bool rec(int k,vector<array<int,2>>&ch,int used,int mina){ if(k==0)return true;
 for(int a=mina;a<n;a++)if(!(used>>a&1))for(int b=0;b<n;b++)if(b!=a&&!(used>>b&1)){ bool ok=true; for(auto&c:ch)if(pat[c[0]][a]!=pat[c[1]][b]){ok=false;break;}
  if(!ok)continue; ch.push_back({a,b}); bool z=rec(k-1,ch,used|1<<a|1<<b,a+1); ch.pop_back(); if(z)return true;} return false;}
bool has(const W&w,int k){ n=w.size()/R; if(2*k>n)return false; vector<vector<int>>p(n); for(int i=0;i<(int)w.size();i++)p[w[i]].push_back(i);
 for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(a!=b){int m=0,i=0,j=0; while(i<R||j<R){ if(j==R||(i<R&&p[a][i]<p[b][j])){m=m*2+1;i++;}else{m=m*2;j++;}} pat[a][b]=m;}
 vector<array<int,2>>ch; return rec(k,ch,0,0);}
int main(int c,char**v){ R=atoi(v[1]); int k=atoi(v[2]),N=atoi(v[3]); size_t cap=atoll(v[4]); // survivors: words with no twins of size k
 vector<W> cur{W(R,0)}; for(int nn=2;nn<=N;nn++){ set<W> nx; size_t tot=0; bool over=false;
  for(auto&w:cur){ // insert new letter whose first occurrence is at the very front: every word arises (delete first letter)
   int L=w.size(); vector<int>g(R-1); function<void(int,int)>f=[&](int i,int s){ if(over)return; if(i==R-1){ W z; z.push_back(nn-1); int gi=0; for(int q=0;q<=L;q++){ while(gi<R-1&&g[gi]==q){z.push_back(nn-1);gi++;} if(q<L)z.push_back(w[q]);} tot++; if(!has(z,k)){nx.insert(canon(z)); if(nx.size()>cap)over=true;} return;} for(int q=s;q<=L;q++){g[i]=q;f(i+1,q);} }; f(0,0); if(over)break;}
  if(over){printf("r=%d k=%d n=%d: more than %zu survivors, stop (so there are such words)\n",R,k,nn,cap);return 0;}
  printf("r=%d n=%d words tried %zu, words with no twins of size %d: %zu\n",R,nn,tot,k,nx.size()); fflush(stdout);
  if(nx.empty())return 0; cur.assign(nx.begin(),nx.end()); }}
