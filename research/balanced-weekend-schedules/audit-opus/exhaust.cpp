// Audit: exhaustive search for valid schedules with D <= BUD, independent of the author's code.
// usage: exhaust N BUD norepeat threads   (N = 4, 6, 8, 10)
// Uses only the definition: D = sum_{t=1}^{m-1} |A_t symdiff B_t| (A_t,B_t = pairs met by local slot t in half 1/2).
// Teams 0..q-1 are the home teams of slot m; WLOG slot m+1 is {k,q+k} (they are away there: weekend rule),
// recorded with negated venue. Symmetry: orbits of S_q acting on k (plus side swap with global venue reversal not used).
// Pruning: running cost + lower bound LBrest. LBrest is proved in extension.md (lookahead bound); set env NOLB=1 to
// search with the trivially valid LBrest=0 instead (used as a cross-check at small budgets).
#include <bits/stdc++.h>
#include <atomic>
#include <thread>
#include <mutex>
using namespace std; typedef unsigned long long u64;
int N,q,m,BUD,NR; bool NOLB; int eid[10][10]; u64 SAME; 
struct Mat{u64 e; int plus;}; // plus = set of teams with sign +1 ; e edges; orientation: plus side home
vector<vector<u64>> pm; // pm[plusmask] = list of edge masks of perfect matchings plus<->minus
u64 homelow(u64 e,int plus);
int eu[45],ev[45];
struct St{u64 A,B; u64 orientKnown, orient; int H,J; int cost;};
atomic<long long> nodes{0},sols{0}; mutex mu; int best=1<<30; map<int,long long> hist;
vector<int> bal; int ALL,BP;
bool ori(u64 e,int plus,u64&K,u64&O){ // orient bit=1 if lower index endpoint has sign +
  u64 o=0; for(u64 x=e;x;x&=x-1){int i=__builtin_ctzll(x); if(plus>>eu[i]&1)o|=1ull<<i;}
  if((O^o)&K&e) return false; K|=e;O|=o;return true;}
int popc(u64 x){return __builtin_popcountll(x);}
struct Path{u64 M[10],Nn[10];int H[10],J[10];};
int lb(const St&s,int t){ if(NOLB) return 0;
  // same-side pairs still to be met in half 1 / half 2
  int r1=popc(SAME&~s.A), r2=popc(SAME&~s.B);
  if(t&1){ // slot t odd done: half1 weekend (t,t+1) half finished: slot t+1 same-side games <= #{x=-1} at t = u (x_t=x_{t+1})
     int u=popc(s.H^BP); r1=max(0,r1-u);
     // half2: even cuts t+1,...: full weekends (t+1,t+2)
  } else { // slot t even done: half2 weekend (t,t+1) pending: y_t=y_{t+1}; y=-1 iff J==B at even t
     int u=N-popc((s.J^BP)&ALL); r2=max(0,r2-u);
  }
  return (r1+1)/2+(r2+1)/2; }
int SPLIT=0; vector<pair<St,Path>> deep; vector<int> dt;
void rec(St s,int t,Path&p){ // slots 1..t done
  if(SPLIT&&t==SPLIT){deep.push_back({s,p});return;}
  nodes++;
  if(t==m){ if(s.A!=s.B) return; sols++; lock_guard<mutex> g(mu); hist[s.cost]++; if(s.cost<best){best=s.cost;
      printf("D=%d\n",s.cost); vector<vector<int>> R(N,vector<int>(2*m));
      for(int a=1;a<=m;a++){ for(int h=0;h<2;h++){u64 e=h?p.Nn[a]:p.M[a];int pl=h?ALL^p.J[a]:p.H[a];
        for(u64 x=e;x;x&=x-1){int i=__builtin_ctzll(x),c=a-1+h*m;bool uh=pl>>eu[i]&1;R[eu[i]][c]=uh?ev[i]+1:-ev[i]-1;R[ev[i]][c]=uh?-eu[i]-1:eu[i]+1;}}}
      for(auto&r:R){for(int v:r)printf("%d ",v);puts("");} fflush(stdout);} return;}
  int u=t+1;
  // half 1 options
  vector<int> hs; if(u%2==0) hs={ALL^s.H}; else if(u==m) hs={BP}; else hs=bal;
  // half 2: J(1)=B, (2,3),(4,5).. weekends
  vector<int> js; if(u%2==1) js={ALL^s.J}; else js=bal;
  u64 full=(1ull<<(N*(N-1)/2))-1;
  for(int h:hs) for(u64 e:pm[h]){ if(e&s.A) continue; if(NR&&u==m&&(e&p.Nn[1])) continue;
    St a=s; a.H=h; if(!ori(e,h,a.orientKnown,a.orient)) continue; a.A|=e; p.M[u]=e;p.H[u]=h;
    // quick bound: half 2 can fix at most q pairs, and adds
    if(s.cost+max(0,popc(a.A^s.B)-q)>BUD) continue;
    for(int j:js) for(u64 f:pm[j]){ if(f&s.B) continue;
      int c=popc(a.A^(s.B|f)); if(s.cost+c>BUD) continue;
      St b=a; b.J=j; if(!ori(f,j,b.orientKnown,b.orient)) continue; b.B|=f; b.cost+=c; if(u<m&&b.cost+lb(b,u)>BUD) continue;
      p.Nn[u]=f;p.J[u]=j; rec(b,u,p);} }
}
int main(int c,char**v){N=atoi(v[1]);BUD=atoi(v[2]);NR=atoi(v[3]);int th=atoi(v[4]);NOLB=getenv("NOLB");q=N/2;m=N-1;ALL=(1<<N)-1;BP=(1<<q)-1;
 int k=0;for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){eid[i][j]=eid[j][i]=k;eu[k]=i;ev[k]=j;k++;if((i<q)==(j<q))SAME|=1ull<<(k-1);}
 pm.resize(1<<N);for(int s=0;s<=ALL;s++)if(popc(s)==q){bal.push_back(s);vector<int>P,Q;for(int i=0;i<N;i++)(s>>i&1?P:Q).push_back(i);
   do{u64 e=0;for(int i=0;i<q;i++)e|=1ull<<eid[P[i]][Q[i]];pm[s].push_back(e);}while(next_permutation(Q.begin(),Q.end()));}
 // slot 1: half 2 fixed; half 1 orbits
 u64 n1=0;for(int i=0;i<q;i++)n1|=1ull<<eid[i][q+i];
 set<pair<int,u64>> seen; vector<pair<St,Path>> jobs;
 for(int h:bal)for(u64 e:pm[h]){ if(m==1)continue; if(seen.count({h,e}))continue;
   vector<int> g(q);iota(g.begin(),g.end(),0);do{int hh=0;u64 ee=0;auto P=[&](int x){return x<q?g[x]:q+g[x-q];};
     for(int i=0;i<N;i++)if(h>>i&1)hh|=1<<P(i);for(u64 x=e;x;x&=x-1){int i=__builtin_ctzll(x);ee|=1ull<<eid[P(eu[i])][P(ev[i])];}seen.insert({hh,ee});}while(next_permutation(g.begin(),g.end()));
   St s{};s.A=e;s.B=n1;s.H=h;s.J=BP;if(!ori(n1,BP,s.orientKnown,s.orient))abort();if(!ori(e,h,s.orientKnown,s.orient))continue;
   s.cost=popc(s.A^s.B);if(s.cost+lb(s,1)>BUD)continue;Path p{};p.M[1]=e;p.Nn[1]=n1;p.H[1]=h;p.J[1]=BP;jobs.push_back({s,p});}
 fprintf(stderr,"jobs %zu\n",jobs.size()); int st=1;
 if(N>=8){SPLIT=2;for(auto&j:jobs){Path p=j.second;rec(j.first,1,p);}SPLIT=0;jobs=deep;st=2;shuffle(jobs.begin(),jobs.end(),mt19937(1));fprintf(stderr,"split %zu\n",jobs.size());}
atomic<int> nx{0};vector<thread> T;
 for(int i=0;i<th;i++)T.emplace_back([&]{int j;while((j=nx++)<(int)jobs.size()){Path p=jobs[j].second;if(N>8&&j%50==0)fprintf(stderr,"job %d\n",j);rec(jobs[j].first,st,p);}});for(auto&t:T)t.join();
 printf("N=%d budget=%d norepeat=%d lookahead=%d: nodes %lld solutions(up to slot-1 orbits) %lld min %d  histogram:",N,BUD,NR,!NOLB,(long long)nodes,(long long)sols,best>1e9?-1:best);for(auto&x:hist)printf(" %d:%lld",x.first,x.second);puts("");}
