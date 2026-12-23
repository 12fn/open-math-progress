// Exhaustive check of one market size and one legal-cycle rule, from the definitions (coalition blocking).
// usage: exhaust n banned-cycle ...      e.g. exhaust 4 01     or: exhaust 3 012
// Every strict profile (each agent: ordered list of objects better than its own) and every change that moves ONE object
// up or newly in, in any number of other agents' lists at once.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <array>
#include <set>
#include <algorithm>
using namespace std;
typedef array<int,4> Z;
int n; set<vector<int>> banned;
vector<vector<int>> cyc(const Z&z,int S){ vector<vector<int>> o; int seen=0;
  for(int s=0;s<n;s++) if((S>>s&1)&&!(seen>>s&1)){ vector<int> c; int u=s; while(!(seen>>u&1)){seen|=1<<u;c.push_back(u);u=z[u];} if(c.size()>1)o.push_back(c);} return o;}
bool legal(const Z&z,int S){ for(auto&c:cyc(z,S)) if(banned.count(c)) return false; return true; }
int main(int ac,char**av){
  n=atoi(av[1]); for(int k=2;k<ac;k++){ vector<int> c; for(char*p=av[k];*p;p++)c.push_back(*p-'0'); rotate(c.begin(),min_element(c.begin(),c.end()),c.end()); banned.insert(c);}
  // lists for each agent
  vector<vector<vector<int>>> L(n); vector<vector<array<int,4>>> rk(n);
  for(int a=0;a<n;a++){ vector<vector<int>> todo={{}}; for(size_t t=0;t<todo.size();t++){auto l=todo[t]; for(int o=0;o<n;o++) if(o!=a&&!count(l.begin(),l.end(),o)){auto m=l;m.push_back(o);todo.push_back(m);}}
    L[a]=todo; for(auto&l:todo){array<int,4> r; r.fill(99); r[a]=l.size(); for(size_t q=0;q<l.size();q++)r[l[q]]=q; rk[a].push_back(r);} }
  int M=L[0].size(); long T=1; for(int a=0;a<n;a++)T*=M;
  // legal allocations; legal internal moves of each coalition
  vector<Z> al; Z p; for(int i=0;i<4;i++)p[i]=i; sort(p.begin(),p.begin()+n);
  do{ if(legal(p,(1<<n)-1)) al.push_back(p);}while(next_permutation(p.begin(),p.begin()+n));
  vector<pair<int,Z>> mv; // coalition, move (all moves fixing the outside pointwise)
  for(auto&z:al) for(int S=1;S<(1<<n);S++){ bool ok=true; for(int a=0;a<n;a++) if((S>>a&1)?!(S>>z[a]&1):z[a]!=a) ok=false; if(ok) mv.push_back({S,z}); }
  vector<unsigned> cm(T); vector<long> hist(30,0);
  auto idx=[&](long t,int*d){for(int a=0;a<n;a++){d[a]=t%M;t/=M;}};
  for(long t=0;t<T;t++){ int d[4]; idx(t,d); unsigned m=0;
    for(size_t k=0;k<al.size();k++){ auto&z=al[k]; bool ok=true; for(int a=0;a<n&&ok;a++) if(rk[a][d[a]][z[a]]==99) ok=false; if(!ok) continue;
      for(auto&q:mv){ bool weak=true,strict=false; for(int a=0;a<n&&weak;a++) if(q.first>>a&1){int x=rk[a][d[a]][q.second[a]],y=rk[a][d[a]][z[a]]; if(x>y)weak=false; if(x<y)strict=true;} if(weak&&strict){ok=false;break;} }
      if(ok) m|=1u<<k; }
    cm[t]=m; hist[__builtin_popcount(m)]++; }
  // improvements of object i inside one list
  long pairs=0,both=0,best=0,worst=0,uu=0; 
  for(int i=0;i<n;i++){
    vector<vector<vector<int>>> up(n); for(int a=0;a<n;a++){ up[a].resize(M); for(int s=0;s<M;s++)for(int t=0;t<M;t++){ if(a==i){if(s==t)up[a][s].push_back(t);continue;}
      auto x=L[a][s],y=L[a][t]; bool ok=rk[a][t][i]<=rk[a][s][i]; x.erase(remove(x.begin(),x.end(),i),x.end()); y.erase(remove(y.begin(),y.end(),i),y.end()); if(ok&&x==y&&!(count(L[a][s].begin(),L[a][s].end(),i)&&!count(L[a][t].begin(),L[a][t].end(),i))) up[a][s].push_back(t);} }
    for(long t=0;t<T;t++){ int d[4]; idx(t,d); int e[4]={0,0,0,0};
      while(true){ long u=0; for(int a=n-1;a>=0;a--)u=u*M+up[a][d[a]][e[a]];
        if(u!=t){ pairs++; unsigned A=cm[t],B=cm[u]; if(A&&B){ both++; int b1=99,w1=-1,b2=99,w2=-1; auto&r=rk[i][d[i]];
          for(size_t k=0;k<al.size();k++){ int v=r[al[k][i]]; if(A>>k&1){b1=min(b1,v);w1=max(w1,v);} if(B>>k&1){b2=min(b2,v);w2=max(w2,v);} }
          best+=b2>b1; worst+=w2>w1; uu+=(__builtin_popcount(A)==1&&__builtin_popcount(B)==1&&b2>b1);} }
        int a=0; while(a<n&&++e[a]==(int)up[a][d[a]].size()) e[a++]=0; if(a==n)break; } } }
  printf("n=%d banned:",n); for(auto&c:banned){printf(" ");for(int v:c)printf("%d",v);} printf(" | profiles %ld, core sizes",T); for(int k=0;k<30;k++) if(hist[k])printf(" %d:%ld",k,hist[k]);
  printf(" | improvements %ld, both cores nonempty %ld, best falls %ld, worst falls %ld, falls with unique cores %ld\n",pairs,both,best,worst,uu);
}
