// All 10 x 12 binary N with row sums 6, column sums 5, pairwise products 2+D_ij. Treatment by treatment;
// state = classes of columns having equal history, choose how many columns of each class get the treatment.
#include <bits/stdc++.h>
using namespace std; int D[10][10]; long nodes;
struct C{int n; int h; int w;}; // count, history mask, weight
bool rec(int i,const vector<C>&cl){ nodes++; if(i==10) return true;
  vector<int> need(i); for(int j=0;j<i;j++) need[j]=2+D[i][j];
  vector<int> ch(cl.size());
  function<bool(size_t,int)> go=[&](size_t s,int left){
    if(s==cl.size()){ if(left) return false; for(int j=0;j<i;j++) if(need[j]) return false; 
      vector<C> nx; for(size_t u=0;u<cl.size();u++){ if(ch[u]) nx.push_back({ch[u],cl[u].h|1<<i,cl[u].w+1}); if(cl[u].n-ch[u]) nx.push_back({cl[u].n-ch[u],cl[u].h,cl[u].w}); }
      for(auto&c:nx) if(c.w>5||c.w+9-i<5) return false; return rec(i+1,nx); }
    int m=min(left,cl[s].n); for(int j=0;j<i;j++) if(cl[s].h>>j&1) m=min(m,need[j]);
    for(int e=0;e<=m;e++){ ch[s]=e; for(int j=0;j<i;j++) if(cl[s].h>>j&1) need[j]-=e; bool r=go(s+1,left-e); for(int j=0;j<i;j++) if(cl[s].h>>j&1) need[j]+=e; if(r) return true; } return false; };
  return go(0,6); }
int main(){ int g; while(scanf("%d",&g)==1){ for(auto&r:D) for(int&x:r) scanf("%d",&x); nodes=0; bool r=rec(0,{{12,0,0}}); printf("G%d %s nodes %ld\n",g,r?"REALIZABLE":"no",nodes); fflush(stdout);} }
