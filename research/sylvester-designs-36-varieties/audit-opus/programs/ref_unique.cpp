// Independent uniqueness check: graph on a 6x6 grid, one neighbour in every other row and every other column,
// girth>=5. m[a][b][i]=j : (a,i)~(b,j), rows a,b. Vertex by vertex DFS; no code from the author.
#include <cstdio>
#include <vector>
#include <cstdint>
#include <set>
#include <map>
#include <algorithm>
using namespace std; typedef uint64_t U; U adj[36]; int m[6][6][6]; long sols=0; vector<vector<U>> S;
bool rowmode; // true: also require one neighbour in every other column
bool ok(int x,int y){ // adding edge xy keeps girth>=5
  if(adj[x]&adj[y])return false; // triangle
  U n=adj[x]; while(n){int u=__builtin_ctzll(n);n&=n-1; if(adj[u]&adj[y])return false;} return true;}
void rec(int a,int b,int i){ if(i==6){i=0;b++; if(b==6){a++;b=a+1;} if(a==5){sols++;S.push_back(vector<U>(adj,adj+36));return;}}
  int x=6*a+i; for(int j=0;j<6;j++){int y=6*b+j; bool bad=false; 
    for(int k=0;k<i;k++) if(m[a][b][k]==j)bad=true; if(bad)continue;
    if(rowmode){ if(j==i)continue; for(int c=0;c<6&&!bad;c++){U r=(1ull<<j)*0x041041041ull; (void)c; if(adj[x]&r)bad=true; U r2=(1ull<<i)*0x041041041ull; if(adj[y]&r2)bad=true;} if(bad)continue; }
    if(!rowmode && a==0 && j!=i) continue; // normalise fibre 0 matchings to identity
    if(!ok(x,y))continue; m[a][b][i]=j; adj[x]|=1ull<<y;adj[y]|=1ull<<x; rec(a,b,i+1); adj[x]&=~(1ull<<y);adj[y]&=~(1ull<<x);} }
int pent(const vector<U>&A){int p=0;for(int x=0;x<36;x++){U n1=A[x],n2=0;for(U n=n1;n;n&=n-1)n2|=A[__builtin_ctzll(n)];n2&=~(1ull<<x);int e=0;for(U n=n2;n;n&=n-1)e+=__builtin_popcountll(A[__builtin_ctzll(n)]&n2);p+=e/2;}return p/5;}
bool iso(const vector<U>&A,const vector<U>&B){ // backtracking isomorphism, BFS order
  vector<int> ord={0},par={-1};U seen=1;for(size_t h=0;h<ord.size();h++)for(U n=A[ord[h]]&~seen;n;n&=n-1){int v=__builtin_ctzll(n);seen|=1ull<<v;ord.push_back(v);par.push_back(ord[h]);}
  if(ord.size()!=36)return false; int f[36];
  auto go=[&](auto&&self,int k,U used)->bool{ if(k==36)return true;int v=ord[k];U c=k?B[f[par[k]]]:~0ull>>28;c&=~used;
    for(;c;c&=c-1){int w=__builtin_ctzll(c);bool g=true;for(int l=0;l<k&&g;l++)g=((A[v]>>ord[l]&1)==(B[w]>>f[ord[l]]&1));if(!g)continue;f[v]=w;if(self(self,k+1,used|1ull<<w))return true;}return false;};
  return go(go,0,0);}
int main(){ for(int mode=0;mode<2;mode++){ rowmode=mode;sols=0;S.clear();for(auto&z:adj)z=0; rec(0,1,0);
  map<int,int>h;int cls=0;vector<vector<U>>rep;for(auto&g:S){h[pent(g)]++;bool f=false;for(auto&r:rep)if(iso(r,g)){f=true;break;}if(!f)rep.push_back(g);}
  printf("%s: %ld labelled solutions, isomorphism classes %zu, pentagons:",mode?"one nbr per other row AND column":"6-fold covers of K6 (fibre 0 normalised)",sols,rep.size());for(auto&x:h)printf(" %d(x%d)",x.first,x.second);puts("");fflush(stdout);} }
