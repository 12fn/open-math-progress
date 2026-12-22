// Referee: state minimum by walking circles. Input: n, then n PD quadruples. Prints min over
// nonorientable states and Seifert-state rank (2g for alternating). Orientability by 2-colouring disks.
#include <bits/stdc++.h>
using namespace std;
int main(){int n;while(cin>>n){vector<array<int,4>>p(n);for(auto&q:p)for(int&x:q){cin>>x;--x;}
 // half-edges: 4*i+j ; other end of the arc
 vector<int> mate(4*n),at(2*n,-1);
 for(int i=0;i<n;i++)for(int j=0;j<4;j++){int a=p[i][j],h=4*i+j;if(at[a]<0)at[a]=h;else{mate[h]=at[a];mate[at[a]]=h;}}
 int best=99,ori=99,bm=0;
 for(int m=0;m<(1<<n);m++){
  auto sm=[&](int h){int i=h/4,j=h%4;return 4*i+((m>>i&1)?3-j:(j^1));}; // 0:01|23  1:03|12
  vector<int> c(4*n,-1),dir(4*n,0);int k=0;
  for(int h=0;h<4*n;h++)if(c[h]<0){int x=h;do{c[x]=k;dir[x]=1;int y=sm(x);c[y]=k;dir[y]=-1;x=mate[y];}while(x!=h);k++;}
  int r=1+n-k; if(r>=best&&r>=ori)continue;
  // surface orientable iff disks can be oriented so each half-twisted band matches.
  // The two smoothing arcs at a crossing: (u,su),(v,sv). u,v opposite-side partners: a half-twisted band
  // between disks preserves orientation iff the arcs run as strands of an oriented smoothing (antiparallel sides
  // glue through the crossing): u->su and v->sv with u opposite to v.
  vector<int> par(k),s(k,0);iota(par.begin(),par.end(),0);
  function<pair<int,int>(int)> f=[&](int a){int t=0;while(par[a]!=a){t^=s[a];a=par[a];}return make_pair(a,t);};
  bool o=true;
  for(int i=0;i<n;i++){int u=4*i,v=4*i+2; // opposite half edges 0 and 2
   // oriented smoothing: strands 0->2 and 1->3(or 3->1): half-edge 0 incoming, 2 outgoing.
   int t=dir[u]==dir[v]; // must differ (one in, one out) else flip
   auto[a,x]=f(c[u]);auto[b,y]=f(c[v]);
   if(a==b){if((x^y)!=t)o=false;}else{par[a]=b;s[a]=x^y^t;}}
  if(o)ori=min(ori,r);else if(r<best){best=r;bm=m;}
 }
 cout<<best<<' '<<ori<<' '<<bm<<'\n';}}
