// Referee's own core engine, from the definitions. Agents 0..n-1; L[a] = acceptable objects, best first (own object last, implicit).
#include <bits/stdc++.h>
using namespace std;
typedef vector<int> V; typedef vector<V> Prof;
inline V rot(V c){ rotate(c.begin(),min_element(c.begin(),c.end()),c.end()); return c; }
// all simple cycles (length>=2) of a digraph
inline void dfs_c(const Prof&G,V&p,vector<char>&on,vector<V>&o){ for(int w:G[p.back()]){ if(w==p[0]&&p.size()>1)o.push_back(p); else if(w>p[0]&&!on[w]){on[w]=1;p.push_back(w);dfs_c(G,p,on,o);p.pop_back();on[w]=0;} } }
inline vector<V> cycles(const Prof&G){ vector<V> o; int n=G.size(); for(int s=0;s<n;s++){V p={s};vector<char> on(n,0);on[s]=1;dfs_c(G,p,on,o);} return o; }
inline int rk(const Prof&L,int a,int o){ for(size_t k=0;k<L[a].size();k++)if(L[a][k]==o)return k; return o==a?(int)L[a].size():1000000; }
// strong core. legal = list of legal cycles (any superset is filtered by acceptability). Returns allocations z.
struct Core{ const Prof&L; vector<V> cy; vector<V> out; int n; size_t limit;
  Core(const Prof&L_,const vector<V>&legal):L(L_),n(L_.size()){ for(auto&c:legal){bool ok=1;for(size_t k=0;k<c.size()&&ok;k++)if(rk(L,c[k],c[(k+1)%c.size()])>=1000000)ok=0; if(ok)cy.push_back(c);} V z(n);iota(z.begin(),z.end(),0); go(0,z); }
  bool blocks(const V&c,const V&z){ bool s=0; for(size_t k=0;k<c.size();k++){int a=c[k],x=rk(L,a,c[(k+1)%c.size()]),y=rk(L,a,z[a]); if(x>y)return 0; if(x<y)s=1;} return s; }
  void go(size_t k,V&z){ if(k==cy.size()){ for(auto&c:cy)if(blocks(c,z))return; out.push_back(z); return; }
    go(k+1,z); auto&c=cy[k]; for(int a:c)if(z[a]!=a)return; for(size_t j=0;j<c.size();j++)z[c[j]]=c[(j+1)%c.size()]; go(k+1,z); for(int a:c)z[a]=a; } };
// worst rank of i over the core; -1 if empty
inline int worst(const Prof&L,const vector<V>&legal,int i){ Core C(L,legal); int w=-1; for(auto&z:C.out)w=max(w,rk(L,i,z[i])); return w; }
inline int bestr(const Prof&L,const vector<V>&legal,int i){ Core C(L,legal); int w=INT_MAX; for(auto&z:C.out)w=min(w,rk(L,i,z[i])); return C.out.empty()?-1:w; }
// search a failure of RI-worst using only arcs of the digraph G (out-lists), legal cycles inside G given.
// returns true and B (before), Af (after), i
inline bool perms(const Prof&G,int a,vector<V>&o){ // all ordered sublists
  int d=G[a].size(); for(int m=0;m<(1<<d);m++){V s;for(int k=0;k<d;k++)if(m>>k&1)s.push_back(G[a][k]);sort(s.begin(),s.end());do o.push_back(s);while(next_permutation(s.begin(),s.end()));} return 1; }
inline bool tryafter(const Prof&A,const vector<V>&legal,Prof&B,int&io){ int n=A.size(); Core C(A,legal); if(C.out.empty())return 0;
  for(int i=0;i<n;i++){ int wa=-1; for(auto&z:C.out)wa=max(wa,rk(A,i,z[i])); if(wa<=0)continue;
    // before: object i lower or absent in ONE agent's list (a chain of one-agent improvements contains a failing one iff all cores nonempty; enough for searching)
    for(int g=0;g<n;g++)if(g!=i){ auto it=find(A[g].begin(),A[g].end(),i); if(it==A[g].end())continue; int pos=it-A[g].begin();
      for(int q=(int)A[g].size();q>pos;q--){ B=A; B[g].erase(B[g].begin()+pos); if(q<(int)A[g].size())B[g].insert(B[g].begin()+q,i);
        int wb=worst(B,legal,i); if(wb>=0&&wb<wa){io=i;return 1;} } } }
  return 0; }
inline bool findfail(const Prof&G,const vector<V>&legal,Prof&B,Prof&A,int&i){ int n=G.size();
  // stage 1: everybody accepts everything; stage 2: all ordered sublists
  for(int st=0;st<2;st++){ vector<vector<V>> op(n); for(int a=0;a<n;a++){ vector<V> t; perms(G,a,t); for(auto&s:t)if(st||s.size()==G[a].size())op[a].push_back(s);} 
    vector<size_t> ix(n,0); while(1){ A.assign(n,{}); for(int a=0;a<n;a++)A[a]=op[a][ix[a]]; if(tryafter(A,legal,B,i))return 1; int k=0; while(k<n&&++ix[k]==op[k].size())ix[k++]=0; if(k==n)break; } }
  return 0; }
