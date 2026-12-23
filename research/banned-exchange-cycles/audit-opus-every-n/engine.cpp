// Referee's own engine. Written from the definitions; shares nothing with ri.py / model.py.
// agents 0..n-1; pref[a] = accepted objects best first (own object implied after them). Cycle = successor map.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <algorithm>
#include <random>
#include <functional>
using namespace std;
typedef vector<int> V;
struct Cy{ int nx[8]; int mem; unsigned long long arc; };
struct Mk{ V p[8]; };                       // a market
static int N; static mt19937_64 rng(12345);
static int rk[8][8];
static void ranks(const Mk&m){ for(int a=0;a<N;a++){ for(int b=0;b<N;b++) rk[a][b]=99; int k=0; for(int o:m.p[a]) rk[a][o]=k++; rk[a][a]=k; } }
struct Al{ int z[8]; int used; };
static void allocs(const vector<Cy>&c, vector<Al>&out){ // all sets of disjoint cycles
  out.clear(); Al e; for(int a=0;a<8;a++) e.z[a]=a; e.used=0; out.push_back(e);
  for(auto&k:c){ size_t s=out.size(); for(size_t j=0;j<s;j++) if(!(out[j].used&k.mem)){ Al q=out[j]; q.used|=k.mem; for(int a=0;a<N;a++) if(k.mem>>a&1) q.z[a]=k.nx[a]; out.push_back(q); } } }
static bool acc(const Cy&k){ for(int a=0;a<N;a++) if(k.mem>>a&1) if(rk[a][k.nx[a]]==99) return false; return true; }
static bool blk(const Cy&k,const Al&z){ bool s=false; for(int a=0;a<N;a++) if(k.mem>>a&1){ int x=rk[a][k.nx[a]],y=rk[a][z.z[a]]; if(x>y) return false; if(x<y) s=true; } return s; }
// worst allotment (object) of every agent in the strong core; false if the core is empty
static vector<Cy> ac; static vector<Al> al;
static bool worst(const Mk&m,const vector<Cy>&F,int*w){ ranks(m); ac.clear(); for(auto&k:F) if(acc(k)) ac.push_back(k); allocs(ac,al); bool any=false;
  for(int a=0;a<N;a++) w[a]=-1;
  for(auto&z:al){ bool b=false; for(auto&k:ac) if(blk(k,z)){b=true;break;} if(b) continue; any=true; for(int a=0;a<N;a++) if(w[a]<0||rk[a][z.z[a]]>rk[a][w[a]]) w[a]=z.z[a]; }
  return any; }
static Mk B_,A_; static int own_;
static bool testpair(const Mk&b,const Mk&a,int i,const vector<Cy>&F){ int w0[8],w1[8]; if(!worst(a,F,w1)) return false; if(!worst(b,F,w0)) return false; // i's list is the same in both
  ranks(a); if(rk[i][w1[i]]>rk[i][w0[i]]){ B_=b;A_=a;own_=i; return true; } return false; }
// all one-agent weakenings of object i in agent q's list
static bool moves(const Mk&a,const vector<Cy>&F,bool all){ int w1[8]; if(!worst(a,F,w1)) return false;
  for(int q=0;q<N;q++) for(size_t t=0;t<a.p[q].size();t++){ int i=a.p[q][t]; Mk b=a; b.p[q].erase(b.p[q].begin()+t);
      if(a.p[i].empty()) continue;
      if(w1[i]==a.p[i][0]) continue; // i has its first choice for sure, cannot have fallen
      int w0[8]; if(worst(b,F,w0)){ ranks(a); if(rk[i][w1[i]]>rk[i][w0[i]]){B_=b;A_=a;own_=i;return true;} }
      if(all) for(size_t s=t+1;s<=b.p[q].size();s++){ Mk c=b; c.p[q].insert(c.p[q].begin()+s,i); if(worst(c,F,w0)){ ranks(a); if(rk[i][w1[i]]>rk[i][w0[i]]){B_=c;A_=a;own_=i;return true;} } } }
  return false; }
// random search. arcs limited to `allow`; markets are unions of a few legal cycles
static bool rnd(const vector<Cy>&F,int tries){ if(F.empty()) return false;
  for(int t=0;t<tries;t++){ int k=2+rng()%3; unsigned long long U=0; for(int j=0;j<k;j++) U|=F[rng()%F.size()].arc; Mk a;
    for(int x=0;x<N;x++){ for(int y=0;y<N;y++) if(U>>(8*x+y)&1) a.p[x].push_back(y); shuffle(a.p[x].begin(),a.p[x].end(),rng); if(a.p[x].size()>1&&rng()%8==0) a.p[x].resize(1+rng()%a.p[x].size()); }
    if(moves(a,F,rng()%8==0)) return true; }
  return false; }
// exhaustive over all markets with arcs inside U (every ordered sublist of the out-arcs); cap on number of markets
static int exh(const vector<Cy>&F,unsigned long long U,double cap){ vector<V> L[8]; double tot=1; for(int x=0;x<N;x++){ V o; for(int y=0;y<N;y++) if(U>>(8*x+y)&1) o.push_back(y);
    function<void(V&)> go=[&](V&c){ L[x].push_back(c); for(int y:o) if(find(c.begin(),c.end(),y)==c.end()){ c.push_back(y); go(c); c.pop_back(); } }; V c; go(c); reverse(L[x].begin(),L[x].end()); tot*=L[x].size(); }
  if(tot>cap) return -1; int ix[8]={0}; for(;;){ Mk a; for(int x=0;x<N;x++) a.p[x]=L[x][ix[x]]; if(moves(a,F,true)) return 1; int x=0; while(x<N&&++ix[x]==(int)L[x].size()) ix[x++]=0; if(x==N) return 0; } }
static Cy mk(const int*c,int k){ Cy r; r.mem=0;r.arc=0; for(int a=0;a<8;a++) r.nx[a]=a; for(int j=0;j<k;j++){ int a=c[j],b=c[(j+1)%k]; r.nx[a]=b; r.mem|=1<<a; r.arc|=1ull<<(8*a+b);} return r; }
static vector<Cy> parse(const int*d,int m){ vector<Cy> F; for(int j=0;j<m;j++){ F.push_back(mk(d+1,d[0])); d+=1+d[0]; } return F; }
// sound test with unknown statuses: must = certainly legal, may = possibly legal
static bool certain(const Mk&b,const Mk&a,int i,const vector<Cy>&must,const vector<Cy>&may){ vector<Cy> mu,ma; vector<Al> z; 
  auto prep=[&](const Mk&m){ ranks(m); mu.clear();ma.clear(); for(auto&k:must) if(acc(k)) mu.push_back(k); for(auto&k:may) if(acc(k)) ma.push_back(k); };
  auto in=[&](const Al&x,const vector<Cy>&K){ for(auto&k:K) if(blk(k,x)) return true; return false; };
  prep(a); allocs(mu,z); int w=-1; for(auto&x:z) if(!in(x,ma)) w=max(w,rk[i][x.z[i]]); if(w<0) return false; int wo=-1; for(int o=0;o<N;o++) if(rk[i][o]==w) wo=o;
  prep(b); allocs(mu,z); bool any=false; for(auto&x:z) if(!in(x,ma)) any=true; if(!any) return false; int wr=rk[i][wo];
  allocs(ma,z); for(auto&x:z) if(rk[i][x.z[i]]>=wr&&!in(x,mu)) return false; return true; }
extern "C" {
void seed(long s){ rng.seed(s); }
// out: owner, then before lists and after lists (len, items)
static void dump(int*o){ *o++=own_; for(const Mk*m:{&B_,&A_}) for(int x=0;x<N;x++){ *o++=m->p[x].size(); for(int y:m->p[x]) *o++=y; } }
int find_rnd(int n,const int*d,int m,int tries,int*out){ N=n; auto F=parse(d,m); if(rnd(F,tries)){ dump(out); return 1; } return 0; }
int find_exh(int n,const int*d,int m,const int*arcs,int na,double cap,int*out){ N=n; auto F=parse(d,m); unsigned long long U=0; for(int j=0;j<na;j++) U|=1ull<<(8*arcs[2*j]+arcs[2*j+1]); int r=exh(F,U,cap); if(r==1) dump(out); return r; }
int find_in(int n,const int*d,int m,const int*arcs,int na,int tries,int*out){ // random orders on ALL the given arcs, sometimes truncated
  N=n; auto F=parse(d,m); unsigned long long U=0; for(int j=0;j<na;j++) U|=1ull<<(8*arcs[2*j]+arcs[2*j+1]);
  for(int t=0;t<tries;t++){ Mk a; for(int x=0;x<N;x++){ for(int y=0;y<N;y++) if(U>>(8*x+y)&1) a.p[x].push_back(y); shuffle(a.p[x].begin(),a.p[x].end(),rng); if(a.p[x].size()&&rng()%5==0) a.p[x].resize(rng()%(a.p[x].size()+1)); } if(moves(a,F,rng()%6==0)){ dump(out); return 1; } }
  return 0; }
// minimise: input the pair in `pr` format, must list d,m and banned list e,k ; keep flags out
int minimise(int n,const int*pr,const int*d,int m,const int*e,int k,int*keepL,int*keepB){ N=n; int i=*pr++; Mk b,a; for(Mk*q:{&b,&a}) for(int x=0;x<N;x++){ int l=*pr++; q->p[x].assign(pr,pr+l); pr+=l; }
  auto L=parse(d,m),X=parse(e,k); vector<Cy> must=L; for(int j=0;j<m;j++)keepL[j]=1; for(int j=0;j<k;j++)keepB[j]=1;
  auto run=[&](){ vector<Cy> mu,ma; for(int j=0;j<m;j++){ ma.push_back(L[j]); if(keepL[j]) mu.push_back(L[j]); } for(int j=0;j<k;j++) if(!keepB[j]) ma.push_back(X[j]); return certain(b,a,i,mu,ma); };
  if(!run()) return 0; for(int j=k-1;j>=0;j--){ keepB[j]=0; if(!run()) keepB[j]=1; } for(int j=m-1;j>=0;j--){ keepL[j]=0; if(!run()) keepL[j]=1; } return 1; }
}
