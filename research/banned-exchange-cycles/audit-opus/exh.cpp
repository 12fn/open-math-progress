// Referee: exhaustive n=3 (all 32 bans) and n=4 (all 2^20 bans up to relabelling, and one banned swap). Blocking is by single legal cycles
// stored as bit masks. This program does NOT check the coalition form; ref.cpp uses that form. The two agree by a one-line argument (AUDIT.md).
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V;
int n; vector<V> C; map<V,int> ID; 
int id(V c){rotate(c.begin(),min_element(c.begin(),c.end()),c.end());return ID.at(c);}
int main(int ac,char**av){ n=atoi(av[1]);
  for(int S=1;S<(1<<n);S++){V v;for(int a=0;a<n;a++)if(S>>a&1)v.push_back(a);if(v.size()<2)continue;do{ID[v]=C.size();C.push_back(v);}while(next_permutation(v.begin()+1,v.end()));}
  int K=C.size(); vector<V> L; {vector<V> q={{}}; for(size_t t=0;t<q.size();t++){auto l=q[t];for(int o=0;o<n-1;o++)if(!count(l.begin(),l.end(),o)){auto m=l;m.push_back(o);q.push_back(m);}} L=q;} int M=L.size(); // o -> agent a+1+o mod n
  vector<vector<V>> rk(n,vector<V>(M,V(n,99))); map<V,int> inv; for(int s=0;s<M;s++){inv[L[s]]=s; for(int a=0;a<n;a++){for(size_t k=0;k<L[s].size();k++)rk[a][s][(a+1+L[s][k])%n]=k; rk[a][s][a]=L[s].size();}}
  vector<V> Z; vector<int> zc; {V p(n);iota(p.begin(),p.end(),0);do{Z.push_back(p);int m=0,seen=0;for(int a=0;a<n;a++)if(!(seen>>a&1)){V c;int u=a;while(!(seen>>u&1)){seen|=1<<u;c.push_back(u);u=p[u];}if(c.size()>1)m|=1<<id(c);}zc.push_back(m);}while(next_permutation(p.begin(),p.end()));}
  int T=1;for(int a=0;a<n;a++)T*=M; struct E{int z,bl;}; vector<vector<E>> T1(T);
  for(int t=0;t<T;t++){ int d[4],x=t;for(int a=0;a<n;a++){d[a]=x%M;x/=M;} for(size_t z=0;z<Z.size();z++){ bool g=true;for(int a=0;a<n;a++)g&=rk[a][d[a]][Z[z][a]]<99; if(!g)continue; int bl=0;
     for(int k=0;k<K;k++){bool w=true,s=false;for(size_t j=0;j<C[k].size();j++){int a=C[k][j],b=C[k][(j+1)%C[k].size()];int u=rk[a][d[a]][b],v=rk[a][d[a]][Z[z][a]];if(u>v)w=false;if(u<v)s=true;}if(w&&s)bl|=1<<k;}
     // blocking by a single legal cycle, as a bit mask
     T1[t].push_back({(int)z,bl}); } }
  // improvements: pairs (t,u,i)
  struct Pr{int t,u;}; vector<vector<Pr>> IM(n); vector<vector<V>> up(n);
  for(int i=0;i<n;i++){ vector<vector<V>> U(n,vector<V>(M)); for(int a=0;a<n;a++)for(int s=0;s<M;s++){ if(a==i){U[a][s]={s};continue;} int o=((i-a-1)%n+n)%n; V l=L[s]; int p=find(l.begin(),l.end(),o)-l.begin(); bool in=p<(int)l.size(); if(in)l.erase(l.begin()+p); U[a][s].push_back(s); for(int q=0;q<=(in?p-1:(int)l.size());q++){V m=l;m.insert(m.begin()+q,o);U[a][s].push_back(inv.at(m));} }
     for(int t=0;t<T;t++){ int d[4],x=t;for(int a=0;a<n;a++){d[a]=x%M;x/=M;} vector<pair<int,int>> cur={{0,1}}; for(int a=0;a<n;a++){vector<pair<int,int>> nx;for(auto&c:cur)for(int s:U[a][d[a]])nx.push_back({c.first+c.second*s,c.second*M});cur=nx;} for(auto&c:cur)if(c.first!=t)IM[i].push_back({t,c.first}); } }
  auto eval=[&](int F,long*out,bool stop){ // out: size0,1,2,3+, pairs, both, best, worst, sharp
     vector<unsigned> co(T); static thread_local vector<int> best; vector<vector<pair<signed char,signed char>>> bw(n,vector<pair<signed char,signed char>>(T)); vector<char> sz(T);
     for(int t=0;t<T;t++){int c=0;int d[4],x=t;for(int a=0;a<n;a++){d[a]=x%M;x/=M;} for(int i=0;i<n;i++)bw[i][t]={99,-1}; for(auto&e:T1[t])if(!(zc[e.z]&F)&&!(e.bl&~F)){c++;for(int i=0;i<n;i++){signed char v=rk[i][d[i]][Z[e.z][i]];bw[i][t].first=min(bw[i][t].first,v);bw[i][t].second=max(bw[i][t].second,v);}} sz[t]=min(c,3);out[sz[t]]++;}
     for(int i=0;i<n;i++)for(auto&p:IM[i]){out[4]++;if(sz[p.t]&&sz[p.u]){out[5]++;bool b=bw[i][p.u].first>bw[i][p.t].first,w=bw[i][p.u].second>bw[i][p.t].second;out[6]+=b;out[7]+=w;out[8]+=b&&sz[p.t]==1&&sz[p.u]==1;if(stop&&(b||w))return;}} };
  auto show=[&](int F){long o[9]={0};eval(F,o,false);printf("n=%d ban",n);for(int k=0;k<K;k++)if(F>>k&1){printf(" ");for(int v:C[k])printf("%d",v);}printf(" | sizes 0:%ld 1:%ld 2:%ld 3+:%ld | pairs %ld both %ld best %ld worst %ld sharp %ld\n",o[0],o[1],o[2],o[3],o[4],o[5],o[6],o[7],o[8]);};
  if(ac>2){for(int k=2;k<ac;k++){int F=0;stringstream s(av[k]);string w;while(getline(s,w,','))if(!w.empty()){V c;for(char x:w)c.push_back(x-'0');F|=1<<id(c);}show(F);}return 0;}
  if(n==3){for(int F=0;F<32;F++)show(F);return 0;}
  vector<vector<int>> act;{V g(n);iota(g.begin(),g.end(),0);do{vector<int>t;for(auto&c:C){V d;for(int v:c)d.push_back(g[v]);t.push_back(id(d));}act.push_back(t);}while(next_permutation(g.begin(),g.end()));}
  vector<int> rep;for(int F=0;F<(1<<K);F++){bool m=true;for(auto&t:act){int G=0;for(int k=0;k<K;k++)if(F>>k&1)G|=1<<t[k];if(G<F){m=false;break;}}if(m)rep.push_back(F);}
  atomic<size_t> nx{0};mutex mu;long ri=0,single=0,agree=0;map<int,long> bysize;vector<string> us; vector<thread> th; for(int q=0;q<6;q++)th.emplace_back([&]{while(true){size_t k=nx++;if(k>=rep.size())return;int F=rep[k];long o[9]={0};eval(F,o,true);bool r=!o[6]&&!o[7],s=!o[2]&&!o[3];
     bool all=true;for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(a!=b){bool g=false;for(int c=0;c<K;c++)if(!(F>>c&1))for(size_t j=0;j<C[c].size();j++)g|=C[c][j]==a&&C[c][(j+1)%C[c].size()]==b;all&=g;}
     lock_guard<mutex> l(mu);ri+=r;single+=s;agree+=r==s;if(r)bysize[__builtin_popcount(F)]++;if(r&&all){string x="usable+RI:";for(int c=0;c<K;c++)if(F>>c&1){x+=" ";for(int v:C[c])x+=char('0'+v);}us.push_back(x);}}});
  for(auto&t:th)t.join();printf("classes %zu strong RI %ld never two %ld agree %ld\n",rep.size(),ri,single,agree);for(auto&s:us)puts(s.c_str());printf("strong-RI classes by number of banned cycles:");for(auto&b:bysize)printf(" %d:%ld",b.first,b.second);puts("");
}
