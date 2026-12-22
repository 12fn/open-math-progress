// referee: every labelled tree on k vertices without edge 1k, with max N(k) < min N(1); find an avoiding red/blue host on 2k-1 vertices.
// enumeration by include/exclude over lexicographic edges with union-find (no Pruefer codes). Hosts: words over C5, own search.
#include <bits/stdc++.h>
using namespace std; typedef unsigned U;
int k,N; mt19937 rng(12345);
struct T{array<uint16_t,10> back; };           // back[v]=bitmask of smaller neighbours
struct H{array<U,24> red; string w;};
vector<T> trees; long total=0;
int uf[10]; vector<pair<int,int>> P; vector<int> ch;
int nds=0;
void leaf(){ total++; uint16_t ad[10]={0}; for(int i:ch){ad[P[i].first]|=1<<P[i].second;ad[P[i].second]|=1<<P[i].first;}
  if(ad[0]>>(k-1)&1) return; int r=__builtin_ctz(ad[0]), s=31-__builtin_clz((U)ad[k-1]); if(!(s<r)) return;
  if(r==s+1){ bool d=true; for(int v=0;v<s;v++) d&=ad[v]==(1<<r); for(int v=r+1;v<k;v++) d&=ad[v]==(1<<s); if(d&&(ad[s]>>r&1)){nds++;return;} }
  T t; t.back.fill(0); for(int v=0;v<k;v++) t.back[v]=ad[v]&((1<<v)-1); trees.push_back(t); }
void en(int i,int left){ if(!left){leaf();return;} if((int)P.size()-i<left) return; auto [a,b]=P[i];
  if(uf[a]!=uf[b]){ int sv[10]; memcpy(sv,uf,sizeof sv); int x=uf[a],y=uf[b]; for(int v=0;v<k;v++) if(uf[v]==x) uf[v]=y; ch.push_back(i); en(i+1,left-1); ch.pop_back(); memcpy(uf,sv,sizeof sv);} en(i+1,left);}
H mk(const string&w){H h;h.w=w;h.red.fill(0);for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(i!=j){int d=abs(w[i]-w[j]);if(d==0||d==1||d==4)h.red[i]|=1u<<j;}return h;}
bool bluefree(const H&h){for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++)if(!(h.red[a]>>b&1)&&!(h.red[a]>>c&1)&&!(h.red[b]>>c&1))return false;return true;}
int im[10];
bool emb(const T&t,const H&h,int v,int last){ if(v==k) return true; U c=(~0u<<(last+1))&((1u<<(N-(k-1-v)))-1);
  for(U b=t.back[v];b;b&=b-1) c&=h.red[im[__builtin_ctz(b)]];
  for(;c;c&=c-1){im[v]=__builtin_ctz(c); if(emb(t,h,v+1,im[v])) return true;} return false;}
long cnt(const T&t,const H&h,int v,int last,long cap){ if(v==k) return 1; U c=(~0u<<(last+1))&((1u<<(N-(k-1-v)))-1); long s=0;
  for(U b=t.back[v];b;b&=b-1) c&=h.red[im[__builtin_ctz(b)]];
  for(;c&&s<cap;c&=c-1){im[v]=__builtin_ctz(c); s+=cnt(t,h,v+1,im[v],cap-s);} return s;}
string rndw(){string w;int bl=5+rng()%4;vector<int> cut; for(int i=0;i<bl-1;i++)cut.push_back(1+rng()%(N-1)); sort(cut.begin(),cut.end()); int q=0;char d='0'+rng()%5;for(int i=0;i<N;i++){while(q<(int)cut.size()&&cut[q]==i){q++;d='0'+rng()%5;}w+=d;}return w;}
bool anneal(const T&t,H&out,int tries){ for(int z=0;z<tries;z++){ string w=rndw(); H h=mk(w); long c=cnt(t,h,0,-1,1e9); double Tm=1.0;
   for(int it=0;it<1500&&c;it++){ string u=w; int m=rng()%3; if(m==0)u[rng()%N]='0'+rng()%5; else if(m==1){int i=rng()%N,j=rng()%N;char x=u[i];u.erase(i,1);u.insert(j,1,x);} else {int i=rng()%(N-1);u[i+1]=u[i];}
     H g=mk(u); long d=cnt(t,g,0,-1,1e9); Tm=1.0*(1-it/1500.0)+0.05; if(d<=c||exp((log(c+1.)-log(d+1.))/Tm*3)>(rng()%1000000)/1e6){w=u;c=d;h=g;} }
   if(!c){out=h;return true;} } return false;}
int main(int ac,char**av){ k=atoi(av[1]);N=2*k-1; for(int a=0;a<k;a++)for(int b=a+1;b<k;b++)P.push_back({a,b}); iota(uf,uf+10,0); en(0,k-1);
  printf("k=%d trees=%ld doublestars=%d to exclude=%zu\n",k,total,nds,trees.size());fflush(stdout);
  vector<T> cur=trees; vector<H> pool; size_t miss=0; int fails=0; long exc=0;
  // random word sweep
  double t0=clock();
  for(int it=0;it<20000&&cur.size();it++){ H h=mk(rndw()); vector<T> q; 
     // sample first
     int hit=0; for(int i=0;i<60;i++) hit+=!emb(cur[rng()%cur.size()],h,0,-1); if(!hit) continue;
     for(auto&t:cur) if(emb(t,h,0,-1)) q.push_back(t); if(q.size()<cur.size()){pool.push_back(h);cur.swap(q);} if((clock()-t0)/CLOCKS_PER_SEC>atof(av[2]))break; }
  printf("after random sweep left %zu hosts %zu %.0fs\n",cur.size(),pool.size(),(clock()-t0)/CLOCKS_PER_SEC);fflush(stdout);
  vector<T> hard;
  while(cur.size()){ T t=cur[rng()%cur.size()]; H h; if(!anneal(t,h,12)){ hard.push_back(t); vector<T> q; for(auto&u:cur) if(u.back!=t.back)q.push_back(u); cur.swap(q);
        printf("HARD");for(int v=0;v<k;v++)for(U b=t.back[v];b;b&=b-1)printf(" %d-%d",__builtin_ctz(b)+1,v+1);puts("");fflush(stdout); continue;}
     pool.push_back(h); string rv(h.w.rbegin(),h.w.rend()); H g=mk(rv); size_t a=cur.size(); vector<T> q; for(auto&u:cur) if(emb(u,h,0,-1)&&emb(u,g,0,-1)) q.push_back(u); pool.push_back(g); assert(q.size()<a); cur.swap(q);
     if(pool.size()%200==0){printf("left %zu hosts %zu hard %zu %.0fs\n",cur.size(),pool.size(),hard.size(),(clock()-t0)/CLOCKS_PER_SEC);fflush(stdout);} }
  // final independent pass
  for(auto&h:pool) if(!bluefree(h)){puts("BLUE TRIANGLE");return 1;}
  size_t un=0; vector<int> ord(pool.size()); iota(ord.begin(),ord.end(),0);
  for(auto&t:trees){ bool ok=false; for(size_t i=0;i<ord.size();i++) if(!emb(t,pool[ord[i]],0,-1)){ok=true; rotate(ord.begin(),ord.begin()+i,ord.begin()+i+1);break;} un+=!ok; }
  printf("DONE k=%d excluded=%zu not excluded=%zu hosts=%zu %.0fs\n",k,trees.size()-un,un,pool.size(),(clock()-t0)/CLOCKS_PER_SEC);
  ofstream f("hosts_k"+to_string(k)+".txt"); for(auto&h:pool) f<<h.w<<"\n"; }
