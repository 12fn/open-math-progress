// referee: enumerate all transversals of the rotation classes hitting every circle of lengths k..N.
// Method: CSP over class variables, unit propagation on hosts, branch on the CLASS with the smallest domain
// (author branches on uncovered rows). Then certify each survivor by exhaustive/own propagation.
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V;
int k; vector<V> cls; map<V,int> id; int P; vector<V> pat;
V st(const V&a){V r(a.size());for(size_t i=0;i<a.size();i++){r[i]=1;for(int x:a)r[i]+=x<a[i];}return r;}
vector<V> clauses; vector<vector<int>> occ; // occ[p] = clauses containing p
int nc; int state[200]; // 0 open,1 chosen,-1 out
vector<int> cnt,sat; vector<int> trail; vector<int> q; // cnt = open literals, sat = chosen literals
long found=0; vector<vector<int>> sols; 
bool assign(int p,int v){ // returns false on conflict
  vector<pair<int,int>> Q={{p,v}};
  while(!Q.empty()){auto [a,s]=Q.back();Q.pop_back(); if(state[a]){if(state[a]!=s)return false;continue;}
    state[a]=s;trail.push_back(a);
    bool bad=false;
    for(int c:occ[a]){cnt[c]--; if(s==1)sat[c]++;}
    for(int c:occ[a]) if(!sat[c]){ if(!cnt[c])bad=true; else if(cnt[c]==1){for(int x:clauses[c])if(!state[x])Q.push_back({x,1});}}
    if(bad)return false;
    int C=a/k; if(s==1){for(int x=C*k;x<C*k+k;x++)if(x!=a)Q.push_back({x,-1});}
  }return true;}
void undo(size_t t){while(trail.size()>t){int a=trail.back();trail.pop_back();for(int c:occ[a]){cnt[c]++;if(state[a]==1)sat[c]--;}state[a]=0;}}
void go(){int best=-1,bd=99;for(int C=0;C<nc;C++){int o=0;bool ch=false;for(int x=C*k;x<C*k+k;x++){ch|=state[x]==1;o+=state[x]==0;}if(!ch&&o<bd){bd=o;best=C;}}
  if(best<0){vector<int>s;for(int C=0;C<nc;C++)for(int r=0;r<k;r++)if(state[C*k+r]==1)s.push_back(r);sols.push_back(s);return;}
  for(int x=best*k;x<best*k+k;x++)if(!state[x]){size_t t=trail.size();if(assign(x,1))go();undo(t);}}
void hosts(int n){V t(n-1);iota(t.begin(),t.end(),2);do{V h={1};h.insert(h.end(),t.begin(),t.end());set<int>s;for(int i=0;i<n;i++){V w;for(int j=0;j<k;j++)w.push_back(h[(i+j)%n]);s.insert(id[st(w)]);}clauses.push_back(V(s.begin(),s.end()));}while(next_permutation(t.begin(),t.end()));}
int main(int c,char**v){k=atoi(v[1]);int N=atoi(v[2]);V t(k-1);iota(t.begin(),t.end(),2);
 do{V h={1};h.insert(h.end(),t.begin(),t.end());for(int r=0;r<k;r++){V w;for(int j=0;j<k;j++)w.push_back(h[(r+j)%k]);id[w]=pat.size();pat.push_back(w);}}while(next_permutation(t.begin(),t.end()));
 P=pat.size();nc=P/k; for(int n=k;n<=N;n++)hosts(n); sort(clauses.begin(),clauses.end());clauses.erase(unique(clauses.begin(),clauses.end()),clauses.end());
 occ.resize(P);for(size_t i=0;i<clauses.size();i++)for(int x:clauses[i])occ[x].push_back(i);
 cnt.resize(clauses.size());sat.assign(clauses.size(),0);for(size_t i=0;i<clauses.size();i++)cnt[i]=clauses[i].size();
 go(); fprintf(stderr,"k=%d hosts<=%d clauses %zu survivors %zu\n",k,N,clauses.size(),sols.size());
 for(auto&s:sols){for(int r:s)putchar('0'+r);puts("");}}
