// Independent checker (audit-opus). Reads a tree as an edge list on stdin:
// first line N, then N-1 lines "u v". Builds L(T) and L(L(T)) literally as
// adjacency lists, verifies tree/connectivity, and computes W by all-source BFS.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
typedef vector<vector<int>> G;
static unsigned __int128 wiener(const G& g){
  int n=g.size(); unsigned long long tot=0; long long bad=0;
  #pragma omp parallel reduction(+:tot,bad)
  { vector<int> dist(n), q(n);
    #pragma omp for schedule(dynamic,64)
    for(int s=0;s<n;s++){ fill(dist.begin(),dist.end(),-1); int h=0,t=0; q[t++]=s; dist[s]=0; unsigned long long acc=0;
      while(h<t){int u=q[h++]; acc+=dist[u]; for(int v:g[u]) if(dist[v]<0){dist[v]=dist[u]+1;q[t++]=v;}}
      if(t!=n) bad++; tot+=acc; } }
  if(bad){fprintf(stderr,"DISCONNECTED\n"); exit(3);}
  return (unsigned __int128)tot/2; // ordered sum / 2
}
static string s128(unsigned __int128 x){ if(!x) return "0"; string s; while(x){s+=char('0'+x%10);x/=10;} reverse(s.begin(),s.end()); return s;}
static G linegraph(const G& g, vector<pair<int,int>>* edges_out=nullptr){
  int n=g.size(); map<pair<int,int>,int> id; vector<pair<int,int>> E;
  for(int u=0;u<n;u++) for(int v:g[u]) if(u<v){ id[{u,v}]=E.size(); E.push_back({u,v}); }
  G L(E.size());
  for(int u=0;u<n;u++){ vector<int> inc; for(int v:g[u]) inc.push_back(id[{min(u,v),max(u,v)}]);
    for(size_t i=0;i<inc.size();i++) for(size_t j=i+1;j<inc.size();j++){ L[inc[i]].push_back(inc[j]); L[inc[j]].push_back(inc[i]); } }
  // sanity: simple graph (no duplicate adjacency) since two edges share at most one endpoint in a simple graph
  if(edges_out) *edges_out=E; return L;
}
int main(){
  int N; if(scanf("%d",&N)!=1) return 1; G T(N); set<pair<int,int>> seen;
  for(int i=0;i<N-1;i++){int u,v; if(scanf("%d %d",&u,&v)!=2) return 1; if(u==v||u<0||v<0||u>=N||v>=N) {fprintf(stderr,"bad edge\n");return 2;}
    if(!seen.insert({min(u,v),max(u,v)}).second){fprintf(stderr,"dup edge\n");return 2;} T[u].push_back(v); T[v].push_back(u);}
  int maxd=0, cntmax=0; for(auto&a:T) maxd=max(maxd,(int)a.size()); for(auto&a:T) if((int)a.size()==maxd) cntmax++;
  auto WT=wiener(T); // also proves connected => N-1 edges => tree
  G L1=linegraph(T); G L2=linegraph(L1);
  auto W2=wiener(L2);
  printf("N=%d maxdeg=%d nmax=%d |L|=%zu |L2|=%zu W(T)=%s W(L2)=%s %s\n",N,maxd,cntmax,L1.size(),L2.size(),s128(WT).c_str(),s128(W2).c_str(), WT==W2?"EQUAL":"DIFF");
  return 0;
}
