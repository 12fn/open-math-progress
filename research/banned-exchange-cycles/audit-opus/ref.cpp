// Referee's own program, written from the definitions in Biro et al. (MOR 2023), sections 2, 3 and 3.3.1. Shares no code with check/.
// Profile: for each agent a strict order of ALL n objects (position array pos[a][o]); acceptable = not after own object.
// Core: IR legal allocations that no coalition S weakly blocks with a permutation of S made of legal cycles (or, mode ANY, of any cycles).
#include <bits/stdc++.h>
using namespace std;
typedef vector<int> V;
struct Prof{ int n; int pos[8][8]; };
static uint64_t enc(V c){ rotate(c.begin(),min_element(c.begin(),c.end()),c.end()); uint64_t e=1; for(int v:c)e=e*8+v; return e; }
typedef set<uint64_t> Fam;                        // a set of banned cycles
struct Move{int S; V w; vector<uint64_t> cyc;};
static vector<Move> MV[9]; static vector<int> FULL[9];
static void init(int n){ if(!MV[n].empty())return; for(int S=1;S<(1<<n);S++){ V m; for(int a=0;a<n;a++)if(S>>a&1)m.push_back(a); V p=m;
  do{ Move q; q.S=S; q.w.assign(n,-1); for(size_t k=0;k<m.size();k++)q.w[m[k]]=p[k];
    int seen=0; for(int a:m) if(!(seen>>a&1)){ V c; int u=a; while(!(seen>>u&1)){seen|=1<<u;c.push_back(u);u=q.w[u];} if(c.size()>1)q.cyc.push_back(enc(c)); }
    if(S==(1<<n)-1)FULL[n].push_back(MV[n].size()); MV[n].push_back(q);}while(next_permutation(p.begin(),p.end())); } }
static bool ok(const Move&q,const Fam&F){ for(auto c:q.cyc) if(F.count(c))return false; return true; }
enum Mode{LEGAL,ANY,WEAKCORE};                   // WEAKCORE: everybody in S strictly better
static vector<V> core(const Prof&P,const Fam&F,Mode M=LEGAL){ int n=P.n; init(n); vector<V> out;
  // only moves whose arcs are acceptable or own can weakly beat an IR allocation
  vector<const Move*> act; for(auto&q:MV[n]){ bool g=true; for(int a=0;a<n&&g;a++) if(q.S>>a&1) g=P.pos[a][q.w[a]]<=P.pos[a][a]; if(g&&(M==ANY||ok(q,F)))act.push_back(&q);}
  for(int k:FULL[n]){ const Move&z=MV[n][k]; bool g=true; for(int a=0;a<n&&g;a++) g=P.pos[a][z.w[a]]<=P.pos[a][a]; if(!g||!ok(z,F))continue;
    bool bl=false; for(auto q:act){ bool weak=true,some=false,all=true; for(int a=0;a<n&&weak;a++) if(q->S>>a&1){int x=P.pos[a][q->w[a]],y=P.pos[a][z.w[a]]; if(x>y)weak=false; if(x<y)some=true; else all=false;}
      if(weak&&(M==WEAKCORE?all:some)){bl=true;break;} }
    if(!bl)out.push_back(z.w); } return out; }
// lists of acceptable objects -> full order (own next, rest behind in index order)
static Prof mk(const vector<V>&L){ Prof P; P.n=L.size(); for(int a=0;a<P.n;a++){ V o=L[a]; o.push_back(a); for(int b=0;b<P.n;b++)if(!count(o.begin(),o.end(),b))o.push_back(b); for(int k=0;k<P.n;k++)P.pos[a][o[k]]=k; } return P; }
static bool improves(const Prof&P,const Prof&Q,int i){ int n=P.n; for(int j=0;j<n;j++){ if(j==i){ for(int o=0;o<n;o++)if(P.pos[j][o]!=Q.pos[j][o])return false; continue; }
   for(int k=0;k<n;k++) if(k!=i&&P.pos[j][k]<=P.pos[j][j]&&P.pos[j][i]<P.pos[j][k]&&!(Q.pos[j][i]<Q.pos[j][k]))return false;                     // (2)
   for(int k=0;k<n;k++)for(int l=0;l<n;l++) if(k!=i&&l!=i&&(P.pos[j][k]<=P.pos[j][l])!=(Q.pos[j][k]<=Q.pos[j][l])){ if(P.pos[j][k]>P.pos[j][j]&&P.pos[j][l]>P.pos[j][j])continue; return false;} } return true; } // (3)
struct Cmp{int a,b;bool best,worst,sharp;};
static Cmp cmp(const Prof&P,const Prof&Q,int i,const Fam&F,Mode M=LEGAL){ auto A=core(P,F,M),B=core(Q,F,M); Cmp r{(int)A.size(),(int)B.size(),false,false,false}; if(A.empty()||B.empty())return r;
  int b1=99,w1=-1,b2=99,w2=-1; for(auto&z:A){int v=P.pos[i][z[i]];b1=min(b1,v);w1=max(w1,v);} for(auto&z:B){int v=P.pos[i][z[i]];b2=min(b2,v);w2=max(w2,v);} r.best=b2>b1; r.worst=w2>w1; r.sharp=A.size()==1&&B.size()==1&&b2>b1; return r; }
static vector<V> cycles(int n){ vector<V> C; for(int S=1;S<(1<<n);S++){ V v; for(int a=0;a<n;a++)if(S>>a&1)v.push_back(a); if(v.size()<2)continue; do C.push_back(v); while(next_permutation(v.begin()+1,v.end())); } return C; }
static mt19937_64 rng(20261222);
static int R(int k){return rng()%k;}
static Prof rnd(int n){ Prof P; P.n=n; for(int a=0;a<n;a++){V o(n);iota(o.begin(),o.end(),0);shuffle(o.begin(),o.end(),rng);for(int k=0;k<n;k++)P.pos[a][o[k]]=k;} return P; }
static Prof bump(const Prof&P,int i){ Prof Q=P; int n=P.n; for(int j=0;j<n;j++) if(j!=i&&R(2)){ int t=R(P.pos[j][i]+1); for(int o=0;o<n;o++) if(o!=i&&P.pos[j][o]>=t&&P.pos[j][o]<P.pos[j][i])Q.pos[j][o]++; Q.pos[j][i]=t; } return Q; }
#define CHECK(x) do{ if(!(x)){ printf("FAILED line %d: %s\n",__LINE__,#x); exit(1);} }while(0)

// ---- Theorem 1: build the failure for a given F exactly as the proof says, then test it.
static const vector<V> P1b={{3,1},{2},{1,3},{2,1,0}},P1a={{3,1},{0,2},{1,3},{2,1,0}},P2b={{3},{3,0},{1,0,3},{2,1}},P2a={{2,3},{3,2,0},{1,0,3},{2,1}};
static vector<V> place(const vector<V>&L,const V&name,const V&mid,int n){ // relabel old agents by name[], subdivide 0->3 by mid
  vector<V> out(n); for(int a=0;a<4;a++)for(int o:L[a]) out[name[a]].push_back((a==0&&o==3&&!mid.empty())?mid[0]:name[o]);
  for(size_t t=0;t<mid.size();t++) out[mid[t]]={t+1<mid.size()?mid[t+1]:name[3]}; return out; }
static int thm1(int n,const Fam&F,const vector<V>&C){ // returns 1..4 = the route used
  auto test=[&](const vector<V>&b,const vector<V>&a,int i){ Prof P=mk(b),Q=mk(a); CHECK(improves(P,Q,i)); Cmp c=cmp(P,Q,i,F); CHECK(c.sharp); };
  for(auto&c:C) if(c.size()==4) for(int r=0;r<4;r++){ V x={c[r],c[(r+1)%4],c[(r+2)%4],c[(r+3)%4]}; // x = 0,3,2,1 of the paper
     V nm={x[0],x[3],x[2],x[1]}; bool B=F.count(enc(x)); 
     if(B&&!F.count(enc({nm[0],nm[3],nm[1]}))){ test(place(P1b,nm,{},n),place(P1a,nm,{},n),nm[0]); return 1; }
     if(!B&&F.count(enc({nm[1],nm[3],nm[2]}))){ test(place(P2b,nm,{},n),place(P2a,nm,{},n),nm[2]); return 2; } }
  bool com=F.count(enc({0,1,2})); for(auto&c:C) if(c.size()==3||c.size()==4) CHECK((bool)F.count(enc(c))==com);
  const V*best=0; for(auto&c:C) if(c.size()>4&&(bool)F.count(enc(c))!=com&&(!best||c.size()<best->size()))best=&c; CHECK(best);
  V c=*best; int k=c.size(); V nm={c[0],c[k-1],c[k-2],c[k-3]}, mid(c.begin()+1,c.begin()+1+k-4);
  if(!com) test(place(P1b,nm,mid,n),place(P1a,nm,mid,n),nm[0]); else test(place(P2b,nm,mid,n),place(P2a,nm,mid,n),nm[2]); return com?4:3; }

// ---- Theorem 4: find a violated rule instance and test the profile pair of the proof
static int thm4(int n,const Fam&F,const vector<V>&C,bool test=true){ auto L=[&](const V&c){return !F.count(enc(c));};
  auto run=[&](vector<V> after,int j,int i){ auto before=after; before[j].erase(find(before[j].begin(),before[j].end(),i)); Prof P=mk(before),Q=mk(after); CHECK(improves(P,Q,i)); Cmp c=cmp(P,Q,i,F); CHECK(c.a==1&&c.b==2&&c.worst); };
  for(int a=0;a<n;a++)for(int b=0;b<n;b++)for(int c=0;c<n;c++) if(a!=b&&b!=c&&a!=c&&L({a,b,c})&&L({a,c,b})&&!L({a,b})&&!L({b,c})){ if(test){vector<V> A(n);A[a]={b,c};A[b]={a,c};A[c]={b,a};run(A,b,a);} return 1; }
  for(auto&c:C) if(c.size()%2==0&&c.size()>2&&!L(c)){ int k=c.size(); bool g=true; for(int t=0;t<k&&g;t++)g=L({c[t],c[(t+1)%k]}); if(g){ if(test){vector<V> A(n);for(int t=0;t<k;t++)A[c[t]]={c[(t+1)%k],c[(t+k-1)%k]};run(A,c[k-1],c[0]);} return 2; } }
  vector<const V*> G; vector<int> mask; for(auto&c:C)if(L(c)){G.push_back(&c);int m=0;for(int v:c)m|=1<<v;mask.push_back(m);}
  for(size_t x=0;x<G.size();x++)for(size_t y=0;y<G.size();y++) if(x!=y&&__builtin_popcount(mask[x]&mask[y])==2){ const V&c=*G[x],&d=*G[y]; for(int b=0;b<n;b++)if((mask[x]&mask[y])>>b&1){ int e=__builtin_ctz((mask[x]&mask[y])&~(1<<b));
     auto arcs=[&](const V&q,int u,int v){V p; size_t k=find(q.begin(),q.end(),u)-q.begin(); while(q[k]!=v){p.push_back(q[k]);k=(k+1)%q.size();} return p;}; // u ... (v excluded)
     V c1=arcs(c,b,e),c2=arcs(c,e,b),d1=arcs(d,b,e),d2=arcs(d,e,b); if((c1.size()==1&&d1.size()==1)||(c2.size()==1&&d2.size()==1))continue;
     V h=c1; h.insert(h.end(),d2.begin(),d2.end()); if(L(h))continue; 
     if(test){vector<V> A(n); auto add=[&](const V&p,int end){for(size_t t=0;t<p.size();t++)A[p[t]].push_back(t+1<p.size()?p[t+1]:end);}; add(c1,e);add(d2,b);add(d1,e);add(c2,b); run(A,d2.back(),b);} return 3; } }
  return 0; }
static bool shortarcs(int n,const Fam&F){ for(int b=0;b<n;b++)for(int c=0;c<n;c++)if(b!=c){ bool g=!F.count(enc({b,c})); for(int h=0;h<n&&!g;h++)if(h!=b&&h!=c)g=!F.count(enc({b,c,h})); if(!g)return false;} return true; }
static bool except(int n,const Fam&F,const vector<V>&C){ if(F.empty())return true; for(int h=0;h<n;h++){ bool g=true; for(auto&c:C) if((bool)count(c.begin(),c.end(),h)==(bool)F.count(enc(c))){g=false;break;} if(g)return true;} return false; }

int main(int ac,char**av){ string m=av[1]; 
 if(m=="t1"){ int n=atoi(av[2]); long N=atol(av[3]); auto C=cycles(n); long cnt[5]={0}; vector<V> lg; for(auto&c:C)if(c.size()>2)lg.push_back(c);
   if(n==4){ for(int b=1;b<(1<<14)-1;b++){ Fam F; for(int k=0;k<14;k++)if(b>>k&1)F.insert(enc(lg[k])); cnt[thm1(4,F,C)]++; } }
   else for(long t=0;t<N;t++){ Fam F; int ty=t%4; if(ty==0){int p=1+R(99); for(auto&c:lg)if(R(100)<p)F.insert(enc(c));} else { bool com=R(2); int minl=5+R(n-4); int p=ty==1?0:1+R(99); size_t one=R(lg.size()); while((int)lg[one].size()<minl)one=R(lg.size());
        for(size_t k=0;k<lg.size();k++){ bool s=com; if((int)lg[k].size()>=minl&&(k==one||R(100)<p))s=!com; if(s)F.insert(enc(lg[k])); } }
      if(F.empty()||F.size()==lg.size())continue; cnt[thm1(n,F,C)]++; }
   printf("theorem 1, n=%d: routes P1 %ld, P2 %ld, P1 subdivided %ld, P2 subdivided %ld; all sharp failures\n",n,cnt[1],cnt[2],cnt[3],cnt[4]); }
 if(m=="t4"){ int n=atoi(av[2]); long N=atol(av[3]); auto C=cycles(n); long cnt[4]={0},ex=0,skip=0;
   auto one=[&](const Fam&F,bool test){ if(!shortarcs(n,F)){skip++;return;} int r=thm4(n,F,C,test); if(except(n,F,C)){CHECK(r==0);ex++;} else {CHECK(r>0);cnt[r]++;} };
   if(n==4){ for(int b=0;b<(1<<20);b++){Fam F; for(int k=0;k<20;k++)if(b>>k&1)F.insert(enc(C[k])); one(F,b%16==0||__builtin_popcount(b)<5);} }
   else for(long t=0;t<N;t++){ Fam F; int ty=t%5; int h=R(n); if(ty==0){int p=1+R(80);for(auto&c:C)if(R(100)<p)F.insert(enc(c));} 
      else { int p=ty==1?0:R(ty==2?3:100); for(auto&c:C){ bool hub=count(c.begin(),c.end(),h); bool ban=ty==4?false:!hub; if(R(1000)<p)ban=!ban; if(ban)F.insert(enc(c)); } if(ty==1||ty==2){int q=R(4); while(q--){auto e=enc(C[R(C.size())]); if(F.count(e))F.erase(e);else F.insert(e);} } }
      one(F,true); }
   printf("theorem 4, n=%d: rule T %ld, rule M %ld, rule X %ld violated and confirmed; exceptions %ld; hypothesis absent %ld\n",n,cnt[1],cnt[2],cnt[3],ex,skip); }
 if(m=="rand"){ // random complete profiles + random improvements for one family. args: n N mode banned...   (hub: h; swap: 01)
   int n=atoi(av[2]); long N=atol(av[3]); string fam=av[4]; Mode M=ac>5?(Mode)atoi(av[5]):LEGAL; auto C=cycles(n); Fam F; if(fam=="hub"){for(auto&c:C)if(!count(c.begin(),c.end(),0))F.insert(enc(c));} else if(fam=="none"); else {V c;for(char x:fam)c.push_back(x-'0');F.insert(enc(c));}
   map<int,long> sz; long be=0,wo=0,sh=0,bo=0; for(long t=0;t<N;t++){ Prof P=rnd(n); int i=R(n); Prof Q=bump(P,i); CHECK(improves(P,Q,i)); Cmp c=cmp(P,Q,i,F,M); sz[c.a]++;sz[c.b]++; bo+=c.a&&c.b; be+=c.best;wo+=c.worst;sh+=c.sharp; }
   printf("random n=%d ban=%s mode=%d: core sizes",n,fam.c_str(),(int)M); for(auto&k:sz)printf(" %d:%ld",k.first,k.second); printf(" | compared %ld best falls %ld worst falls %ld sharp %ld\n",bo,be,wo,sh); }
 if(m=="cert"){ // the explicit examples
   auto sh=[&](const char*nm,vector<V> b,vector<V> a,int i,Fam F){ Prof P=mk(b),Q=mk(a); CHECK(improves(P,Q,i)); for(int M=0;M<3;M++){ auto A=core(P,F,(Mode)M),B=core(Q,F,(Mode)M); Cmp c=cmp(P,Q,i,F,(Mode)M); printf("%s mode %d: before",nm,M); for(auto&z:A){printf(" (");for(int v:z)printf("%d",v);printf(")");} printf(" after"); for(auto&z:B){printf(" (");for(int v:z)printf("%d",v);printf(")");} printf(" best %d worst %d sharp %d\n",c.best,c.worst,c.sharp);} };
   sh("example0",{{1,2,3},{2,3,0},{0,3,1},{0,1,2}},{{1,2,3},{2,3,0},{0,3,1},{1,0,2}},1,{enc({0,1,2})});
   sh("P1",P1b,P1a,0,{enc({0,3,2,1})}); sh("P2",P2b,P2a,2,{enc({1,3,2})});
   sh("thm3.3",{{1,2},{3},{1},{0}},{{1,2},{0,3},{1},{0}},0,{enc({0,1})}); sh("thm3.4",{{1,2},{0,4},{1},{4},{0,3}},{{1,2},{0,4},{3,1},{4},{0,3}},3,{enc({0,1})}); }
}
