// Referee extension: ordinary core (a coalition blocks only if ALL its members are strictly better off), exactly one banned cycle.
#define main main0
#include "ref.cpp"
#undef main
static void t(const char*nm,vector<V> b,vector<V> a,int i,V ban){ Prof P=mk(b),Q=mk(a);Fam F={enc(ban)};CHECK(improves(P,Q,i));Cmp c=cmp(P,Q,i,F,WEAKCORE);Cmp u=cmp(P,Q,i,{},WEAKCORE);CHECK(c.best);CHECK(!u.best);printf("%s n=%d: core sizes %d -> %d, best allotment falls; without the ban it does not\n",nm,P.n,c.a,c.b);}
int main(){
 t("ban of length 2",{{3,1},{2,0},{3,0,1},{2}},{{1,3},{2,0},{3,0,1},{2}},1,{0,1});
 t("ban of length 3",{{1},{0,3},{1,0},{2}},{{1},{0,2,3},{1,0},{2}},2,{0,1,2});
 for(int k=4;k<=7;k++){ vector<V> A={{1},{3,2},{3},{2,0,1}}; V ban={0,1}; if(k>4){A[1]={3,4};for(int m=4;m<k;m++){A.push_back({m+1<k?m+1:2});ban.push_back(m);}} ban.push_back(2);ban.push_back(3); auto B=A;B[0]={}; t(("ban of length "+to_string(k)).c_str(),B,A,1,ban);} 
 // n=2,3 exhaustive: no RI-best failure for any set of banned cycles (ordinary core)
 for(int n=2;n<=3;n++){ auto C=cycles(n); vector<Prof> all; vector<vector<V>> ls(n); for(int a=0;a<n;a++){V o;for(int b=0;b<n;b++)if(b!=a)o.push_back(b); ls[a].push_back({});for(int x:o)ls[a].push_back({x}); if(n==3){ls[a].push_back({o[0],o[1]});ls[a].push_back({o[1],o[0]});}}
  vector<vector<V>> cur={{}};for(int a=0;a<n;a++){vector<vector<V>> nx;for(auto&c:cur)for(auto&l:ls[a]){auto d=c;d.push_back(l);nx.push_back(d);}cur=nx;}for(auto&c:cur)all.push_back(mk(c));
  long bad=0,pairs=0,empty=0;for(int b=0;b<(1<<C.size());b++){Fam F;for(size_t k=0;k<C.size();k++)if(b>>k&1)F.insert(enc(C[k])); for(auto&P:all)for(auto&Q:all)for(int i=0;i<n;i++)if(improves(P,Q,i)){pairs++;Cmp c=cmp(P,Q,i,F,WEAKCORE);bad+=c.best;empty+=!c.a||!c.b;}}
  printf("n=%d all %d bans: %ld improvements, RI-best failures %ld, empty %ld\n",n,1<<C.size(),pairs,bad,empty);} }
