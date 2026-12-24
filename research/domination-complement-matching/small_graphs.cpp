// all graphs with n<=9 vertices (every isomorphism type at least once): gamma(G), gamma(co-G), matching number
#include <cstdio>
#include <vector>
#include <set>
#include <algorithm>
#include <map>
#include <cstring>
#include <array>
using namespace std; typedef unsigned U; typedef unsigned long long L;
int n; 
struct Gr{U N[10];};
L enc(const Gr&g,const int*p){L r=0;int k=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++,k++)if(g.N[p[i]]>>p[j]&1)r|=1ull<<k;return r;}
L best;int perm[10];int cls[10];
void rec(const Gr&g,int k,U used,vector<vector<int>>&cells,int c,int left){ if(k==n){L e=enc(g,perm);if(e<best)best=e;return;}
 if(left==0){c++;left=cells[c].size();}
 for(int v:cells[c])if(!(used>>v&1)){perm[k]=v;rec(g,k+1,used|1u<<v,cells,c,left-1);} }
L canon(const Gr&g){vector<L>col(n,1);for(int r=0;r<4;r++){vector<L>nc(n);for(int i=0;i<n;i++){vector<L>s;for(int j=0;j<n;j++)if(g.N[i]>>j&1)s.push_back(col[j]);sort(s.begin(),s.end());L h=col[i]*1000003+17;for(L x:s)h=h*6364136223846793005ull+x*31+7;nc[i]=h;}col=nc;}
 map<L,vector<int>>m;for(int i=0;i<n;i++)m[col[i]].push_back(i);vector<vector<int>>cells;for(auto&q:m)cells.push_back(q.second);best=~0ull;rec(g,0,0,cells,0,cells[0].size());return best;}
Gr dec(L e){Gr g;memset(&g,0,sizeof g);int k=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++,k++)if(e>>k&1){g.N[i]|=1u<<j;g.N[j]|=1u<<i;}return g;}
bool cover(const U*N,U c,int k){U all=(1u<<n)-1;if(c==all)return 1;if(!k)return 0;int v=__builtin_ctz(~c&all);U w=N[v]|1u<<v;while(w){int x=__builtin_ctz(w);w&=w-1;if(cover(N,c|N[x]|1u<<x,k-1))return 1;}return 0;}
int dom(const U*N){for(int k=1;;k++)if(cover(N,0,k))return k;}
int mat(const U*N,U left){if(!left)return 0;int v=__builtin_ctz(left);left&=left-1;int b=mat(N,left);U w=N[v]&left;while(w){int x=__builtin_ctz(w);w&=w-1;b=max(b,1+mat(N,left&~(1u<<x)));}return b;}
int main(){n=1;vector<L>cur={0};map<array<int,4>,long>T;long viol=0;set<L>eq9;
 auto test=[&](const Gr&g){U H[10];U all=(1u<<n)-1;for(int i=0;i<n;i++)H[i]=all&~g.N[i]&~(1u<<i);int a=dom(g.N),b=dom(H),m=mat(g.N,all);int s=m-(a-1)*(b-1);if(s<0)viol++;if(min(a,b)>=2&&s<=0){printf("n %d a %d b %d mu %d slack %d code %llu\n",n,a,b,m,s,canon(g));}
  if(min(a,b)>=3)T[array<int,4>{n,a,b,s}]++;};
 for(int t=2;t<=9;t++){vector<L>prev=cur;set<L>nx;long cnt=0;for(L e:prev){n=t-1;Gr g=dec(e);n=t;for(U S=0;S<(1u<<(t-1));S++){Gr h=g;h.N[t-1]=S;for(int i=0;i<t-1;i++)if(S>>i&1)h.N[i]|=1u<<(t-1);if(t<9){nx.insert(canon(h));}else{cnt++;test(h);}}}
  if(t<9){cur.assign(nx.begin(),nx.end());for(L e:cur)test(dec(e));printf("n %d graphs %zu\n",t,cur.size());}else printf("n 9 graphs with repetition %ld\n",cnt);fflush(stdout);}
 printf("violations %ld\n",viol);for(auto&q:T)printf("n %d gamma %d cogamma %d slack %d : %ld\n",q.first[0],q.first[1],q.first[2],q.first[3],q.second);}
