// Second exact method on the SAME literal graphs (for trees too large for
// all-pairs BFS). Generic for any connected graph: iteratively peel degree-1
// vertices, carrying (count, distance-sum) of each hanging tree onto its
// attachment vertex (exact by the cut-vertex property), then run BFS from
// every vertex of the remaining 2-core. No knowledge of quipus or (1)-(4).
#include <bits/stdc++.h>
#include <omp.h>
using namespace std; typedef vector<vector<int>> G; typedef __int128 I;
static string s128(I x){ if(!x) return "0"; bool neg=x<0; if(neg)x=-x; string s; while(x){s+=char('0'+(int)(x%10));x/=10;} if(neg)s+='-'; reverse(s.begin(),s.end()); return s;}
static G linegraph(const G& g){ int n=g.size(); vector<int> off(n+1,0);
  // id of edge (u,v), u<v, via sorted adjacency
  vector<vector<int>> eid(n); long long E=0;
  for(int u=0;u<n;u++){ eid[u].assign(g[u].size(),-1); }
  for(int u=0;u<n;u++) for(size_t i=0;i<g[u].size();i++){ int v=g[u][i]; if(u<v){ eid[u][i]=E; auto it=find(g[v].begin(),g[v].end(),u); eid[v][it-g[v].begin()]=E; E++; } }
  G L(E);
  for(int u=0;u<n;u++){ auto&inc=eid[u]; for(size_t i=0;i<inc.size();i++) for(size_t j=i+1;j<inc.size();j++){ L[inc[i]].push_back(inc[j]); L[inc[j]].push_back(inc[i]); } }
  return L; }
static I wiener(const G& g){ int n=g.size(); vector<long long> cnt(n,1), sd(n,0); vector<int> deg(n); vector<char> gone(n,0);
  I acc=0; deque<int> q; for(int v=0;v<n;v++){deg[v]=g[v].size(); if(deg[v]==1) q.push_back(v);} int left=n;
  while(!q.empty() && left>1){ int u=q.front(); q.pop_front(); if(gone[u]||deg[u]!=1) continue; int z=-1; for(int v:g[u]) if(!gone[v]){z=v;break;}
    acc += (I)sd[u]*cnt[z] + (I)cnt[u]*cnt[z] + (I)cnt[u]*sd[z]; cnt[z]+=cnt[u]; sd[z]+=sd[u]+cnt[u]; gone[u]=1; left--; deg[z]--; if(deg[z]==1) q.push_back(z); }
  vector<int> core; for(int v=0;v<n;v++) if(!gone[v]) core.push_back(v);
  int c=core.size(); I tot=0; long long bad=0;
  #pragma omp parallel reduction(+:bad)
  { vector<int> dist(n,-1), qq; qq.reserve(c); I loc=0;
    #pragma omp for schedule(dynamic,8)
    for(int i=0;i<c;i++){ int s=core[i]; qq.clear(); qq.push_back(s); dist[s]=0; size_t h=0;
      while(h<qq.size()){int u=qq[h++]; for(int v:g[u]) if(!gone[v]&&dist[v]<0){dist[v]=dist[u]+1;qq.push_back(v);}}
      if((int)qq.size()!=c) bad++;
      for(int u:qq){ if(u>s){ loc += (I)cnt[s]*cnt[u]*dist[u] + (I)cnt[u]*sd[s] + (I)cnt[s]*sd[u]; } dist[u]=-1; } }
    #pragma omp critical
    tot+=loc; }
  if(bad){fprintf(stderr,"DISCONNECTED\n"); exit(3);} return acc+tot; }
int main(){ int N; if(scanf("%d",&N)!=1) return 1; G T(N);
  for(int i=0;i<N-1;i++){int u,v; if(scanf("%d %d",&u,&v)!=2) return 1; T[u].push_back(v); T[v].push_back(u);}
  int maxd=0,nm=0; for(auto&a:T) maxd=max(maxd,(int)a.size()); for(auto&a:T) nm+=((int)a.size()==maxd);
  I WT=wiener(T); G L1=linegraph(T); G L2=linegraph(L1); G().swap(L1); I W2=wiener(L2);
  printf("[peel] N=%d maxdeg=%d nmax=%d |L2|=%zu W(T)=%s W(L2)=%s %s\n",N,maxd,nm,L2.size(),s128(WT).c_str(),s128(W2).c_str(),WT==W2?"EQUAL":"DIFF"); }
