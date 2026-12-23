// Exhaustive check of every legal-cycle rule on four agents, from the definitions (coalition blocking).
// all 2^20 families of legal cycles on 4 agents, one per relabelling class. usage: exhaust_all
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
int main(){
  n=4;
  // lists for each agent
  vector<vector<vector<int>>> L(n); vector<vector<array<int,4>>> rk(n);
  for(int a=0;a<n;a++){ vector<vector<int>> todo={{}}; for(size_t t=0;t<todo.size();t++){auto l=todo[t]; for(int o=0;o<n;o++) if(o!=a&&!count(l.begin(),l.end(),o)){auto m=l;m.push_back(o);todo.push_back(m);}}
    L[a]=todo; for(auto&l:todo){array<int,4> r; r.fill(99); r[a]=l.size(); for(size_t q=0;q<l.size();q++)r[l[q]]=q; rk[a].push_back(r);} }
  int M=L[0].size(); long T=1; for(int a=0;a<n;a++)T*=M;

  vector<vector<vector<vector<int>>>> UP(n);
  for(int i=0;i<n;i++){
    vector<vector<vector<int>>> up(n); for(int a=0;a<n;a++){ up[a].resize(M); for(int s=0;s<M;s++)for(int t=0;t<M;t++){ if(a==i){if(s==t)up[a][s].push_back(t);continue;}
      auto x=L[a][s],y=L[a][t]; bool ok=rk[a][t][i]<=rk[a][s][i]; x.erase(remove(x.begin(),x.end(),i),x.end()); y.erase(remove(y.begin(),y.end(),i),y.end()); if(ok&&x==y&&!(count(L[a][s].begin(),L[a][s].end(),i)&&!count(L[a][t].begin(),L[a][t].end(),i))) up[a][s].push_back(t);} }

    UP[i]=up; }
  vector<vector<int>> C; for(int S=1;S<16;S++){ vector<int> v; for(int a=0;a<4;a++) if(S>>a&1)v.push_back(a); if(v.size()<2)continue; do C.push_back(v); while(next_permutation(v.begin()+1,v.end())); }
  int K=C.size(); vector<vector<int>> act; int g[4]={0,1,2,3};
  do{ vector<int> t; for(auto&c:C){ vector<int> d; for(int v:c)d.push_back(g[v]); rotate(d.begin(),min_element(d.begin(),d.end()),d.end()); t.push_back(find(C.begin(),C.end(),d)-C.begin()); } act.push_back(t);}while(next_permutation(g,g+4));
  vector<bool> seen(1<<K); long classes=0,ri=0,single=0,agree=0,riu=0,exact=0;
  vector<unsigned> cm(T);
  for(int F=0;F<(1<<K);F++){ if(seen[F])continue; classes++; for(auto&t:act){int G=0; for(int k=0;k<K;k++) if(F>>k&1)G|=1<<t[k]; seen[G]=true;}
    banned.clear(); for(int k=0;k<K;k++) if(F>>k&1) banned.insert(C[k]);
    bool multi=false,empty=false,fail=false;
  vector<Z> al; Z p; for(int i=0;i<4;i++)p[i]=i; sort(p.begin(),p.begin()+n);
  do{ if(legal(p,(1<<n)-1)) al.push_back(p);}while(next_permutation(p.begin(),p.begin()+n));
  vector<pair<int,Z>> mv; // coalition, move (all moves fixing the outside pointwise)
  for(auto&z:al) for(int S=1;S<(1<<n);S++){ bool ok=true; for(int a=0;a<n;a++) if((S>>a&1)?!(S>>z[a]&1):z[a]!=a) ok=false; if(ok) mv.push_back({S,z}); }
  auto idx=[&](long t,int*d){for(int a=0;a<n;a++){d[a]=t%M;t/=M;}};
  for(long t=0;t<T;t++){ int d[4]; idx(t,d); unsigned m=0;
    for(size_t k=0;k<al.size();k++){ auto&z=al[k]; bool ok=true; for(int a=0;a<n&&ok;a++) if(rk[a][d[a]][z[a]]==99) ok=false; if(!ok) continue;
      for(auto&q:mv){ bool weak=true,strict=false; for(int a=0;a<n&&weak;a++) if(q.first>>a&1){int x=rk[a][d[a]][q.second[a]],y=rk[a][d[a]][z[a]]; if(x>y)weak=false; if(x<y)strict=true;} if(weak&&strict){ok=false;break;} }
      if(ok) m|=1u<<k; }
    cm[t]=m; multi|=__builtin_popcount(m)>1; empty|=!m; }
  for(int i=0;i<n&&!fail;i++){ auto&up=UP[i];
    for(long t=0;t<T&&!fail;t++){ int d[4]; idx(t,d); int e[4]={0,0,0,0};
      while(true){ long u=0; for(int a=n-1;a>=0;a--)u=u*M+up[a][d[a]][e[a]];
        if(u!=t){ unsigned A=cm[t],B=cm[u]; if(A&&B){ int b1=99,w1=-1,b2=99,w2=-1; auto&r=rk[i][d[i]];
          for(size_t k=0;k<al.size();k++){ int v=r[al[k][i]]; if(A>>k&1){b1=min(b1,v);w1=max(w1,v);} if(B>>k&1){b2=min(b2,v);w2=max(w2,v);} }
          fail|=b2>b1||w2>w1;} }
        int a=0; while(a<n&&++e[a]==(int)up[a][d[a]].size()) e[a++]=0; if(a==n)break; } } }

    ri+=!fail; single+=!multi; exact+=!multi&&!empty; agree+=(!fail)==(!multi);
    if(!fail){ bool all=true; for(int a=0;a<4;a++)for(int b=0;b<4;b++) if(a!=b){ bool ok=false; for(int k=0;k<K;k++) if(!(F>>k&1)) for(size_t q=0;q<C[k].size();q++) if(C[k][q]==a&&C[k][(q+1)%C[k].size()]==b) ok=true; all&=ok; }
      if(all){ riu++; printf("every arc usable and strong RI: banned"); for(auto&c:banned){printf(" ");for(int v:c)printf("%d",v);} printf("\n"); } }
  }
  printf("K=%d classes %ld | strong RI holds %ld | core never has two elements %ld | the two agree in %ld | core always exactly one %ld | strong RI and every arc usable %ld\n",K,classes,ri,single,agree,exact,riu);
}
