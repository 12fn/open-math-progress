// Referee's own enumeration: cubic graphs of girth>=8 on V vertices, rooted at a vertex ball of radius 3.
// 0 root; 1-3; 4-9; 10-21 leaves; 22.. extras. Weighted labelled count of completions, bucketed by isomorphism hash.
#include <bits/stdc++.h>
#include <thread>
#include <mutex>
#include <atomic>
using namespace std; typedef uint64_t u64; typedef unsigned __int128 u128;
static int V; static bool bip; 
static u64 mix(u64 x){x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);}
struct G{int d[48];int a[48][3];int f0,f1;};
static int E0,E1,B0; // general: extras 22..V-1 pool0. bip: black extras 22..E0-1, white extras E0..V-1
static u64 blackmask,whitemask;
struct Rec{G g;u128 w;u64 n;};
struct W{
 G g; unordered_map<u64,Rec> m; u64 nodes=0; vector<G>* out=nullptr; vector<u128>*ow=nullptr; vector<int>*of=nullptr; int splitDepth=-1;
 void add(int x,int y){g.a[x][g.d[x]++]=y;g.a[y][g.d[y]++]=x;}
 void del(int x,int y){g.d[x]--;g.d[y]--;}
 u64 ballx(int s,int r,int skip=-1){u64 seen=1ull<<s,fr=seen;while(r--){u64 nx=0;for(u64 f=fr;f;f&=f-1){int i=__builtin_ctzll(f);for(int k=0;k<g.d[i];k++)nx|=1ull<<g.a[i][k];}fr=nx&~seen;seen|=fr;if(!fr)break;}return seen;}
 u64 hash(){ // closed walk counts at each vertex to 14 then 6 rounds refinement
  static thread_local int A[48][48],B[48][48]; u64 c[48],e[48];
  for(int i=0;i<V;i++){int x[48]={0},y[48];x[i]=1;u64 h=0;for(int s=1;s<=7;s++){for(int j=0;j<V;j++)y[j]=x[g.a[j][0]]+x[g.a[j][1]]+x[g.a[j][2]];u64 t=0,o=0;for(int j=0;j<V;j++){t+=(u64)y[j]*y[j];o+=(u64)y[j]*x[j];}memcpy(x,y,sizeof x);h=mix(h^t)+mix(o+77);}c[i]=h;}
  for(int r=0;r<8;r++){for(int i=0;i<V;i++)e[i]=mix(c[i])+mix(c[g.a[i][0]]^5)+mix(c[g.a[i][1]]^5)+mix(c[g.a[i][2]]^5);memcpy(c,e,sizeof c);}
  u64 h=0;for(int i=0;i<V;i++)h+=mix(c[i]);return h;}

 // pool id of the vertices v may attach to: general 0; bip: black->white pool1, white->black pool0
 void rec(u128 w,int depth){
  nodes++;
  if(depth==splitDepth){out->push_back(g);ow->push_back(w);return;}
  int best=-1,bs=1000;u64 bo=0,open=0;
  for(int i=10;i<V;i++)if(g.d[i]<3)open|=1ull<<i;
  if(!open){u64 h=hash();auto it=m.find(h);if(it==m.end())m[h]=Rec{g,w,1};else{it->second.w+=w;it->second.n++;}return;}
  const u64 extra=((1ull<<V)-1)&~((1ull<<22)-1);
  for(int i=10;i<V;i++)if(g.d[i]<3&&g.d[i]>0){u64 o=open&~ballx(i,6);if(i<22)o&=extra; if(bip)o&=(whitemask>>i&1)?blackmask:whitemask;
    int s=__builtin_popcountll(o)-(3-g.d[i]);if(s<0)return;if(s<bs){bs=s;best=i;bo=o;}}
  if(best<0)return;
  u64 fresh=0;for(int i=22;i<V;i++)if(!g.d[i])fresh|=1ull<<i;
  attach(best,3-g.d[best],bo&~fresh,bo&fresh,w,depth);
 }
 void attach(int v,int need,u64 old,u64 fr,u128 w,int depth){
  int nf=__builtin_popcountll(fr);int fv[48],q=0;for(u64 t=fr;t;t&=t-1)fv[q++]=__builtin_ctzll(t);
  for(int j=0;j<=need&&j<=nf;j++){u128 ww=w;if(j==1)ww*=nf;if(j==2)ww*=nf*(nf-1)/2;if(j==3)ww*=nf*(nf-1)*(nf-2)/6;
   for(int k=0;k<j;k++)add(v,fv[k]);
   pick(v,need-j,old,ww,depth);
   for(int k=j-1;k>=0;k--)del(v,fv[k]);}}
 void pick(int v,int k,u64 cand,u128 w,int depth){
  if(!k){rec(w,depth+1);return;}
  u64 ball=ballx(v,6);
  for(u64 c=cand&~ball;c;c&=c-1){int x=__builtin_ctzll(c);add(v,x);pick(v,k-1,c&(c-1),w,depth);del(v,x);}}
};
static void colours(const G&g,vector<u64>&c){ // partial graph colours; bip colour included via distance parity class
 c.assign(V,0);for(int i=0;i<V;i++)c[i]=mix(g.d[i]+(bip?(blackmask>>i&1)*10:0));
 vector<u64>e(V);for(int r=0;r<14;r++){for(int i=0;i<V;i++){e[i]=mix(c[i]);for(int k=0;k<g.d[i];k++)e[i]+=mix(c[g.a[i][k]]^5);}c=e;}}
static u64 cyc(const G&g,int s,u64&h){return 0;}
static bool iso(const G&A,const vector<u64>&ca,const G&B,const vector<u64>&cb){
 vector<int> ord,par;vector<char>s(V);ord.push_back(0);par.push_back(-1);s[0]=1;for(size_t i=0;i<ord.size();i++)for(int k=0;k<A.d[ord[i]];k++){int y=A.a[ord[i]][k];if(!s[y]){s[y]=1;ord.push_back(y);par.push_back(ord[i]);}}
 int n=ord.size();int tb=0;for(int i=0;i<V;i++)tb+=B.d[i]>0;if(tb!=n)return false;
 vector<u64>aa(V),ab(V);for(int i=0;i<V;i++){for(int k=0;k<A.d[i];k++)aa[i]|=1ull<<A.a[i][k];for(int k=0;k<B.d[i];k++)ab[i]|=1ull<<B.a[i][k];}
 vector<int>im(V,-1);u64 used=0;
 function<bool(int)>go=[&](int i)->bool{if(i==n)return true;int x=ord[i];
  auto tr=[&](int y){if((used>>y&1)||A.d[x]!=B.d[y]||ca[x]!=cb[y])return false;for(int q=0;q<i;q++)if((aa[x]>>ord[q]&1)!=(ab[y]>>im[ord[q]]&1))return false;im[x]=y;used|=1ull<<y;if(go(i+1))return true;used&=~(1ull<<y);return false;};
  if(i==0){for(int y=0;y<V;y++)if(B.d[y]&&tr(y))return true;}else{int p=im[par[i]];for(int k=0;k<B.d[p];k++)if(tr(B.a[p][k]))return true;}return false;};
 return go(0);}
static u64 autg(const G&g){ // count automorphisms by BFS extension
 vector<int> ord{0},par{-1};vector<char>s(V);s[0]=1;for(size_t i=0;i<ord.size();i++)for(int k=0;k<3;k++){int y=g.a[ord[i]][k];if(!s[y]){s[y]=1;ord.push_back(y);par.push_back(ord[i]);}}
 if((int)ord.size()!=V)abort();
 vector<u64> adj(V);for(int i=0;i<V;i++)for(int k=0;k<3;k++)adj[i]|=1ull<<g.a[i][k];
 vector<int> im(V,-1);u64 used=0,cnt=0;
 function<void(int)> go=[&](int i){if(i==V){cnt++;return;}int x=ord[i];
  auto tr=[&](int y){if(used>>y&1)return;for(int q=0;q<i;q++)if((adj[x]>>ord[q]&1)!=(adj[y]>>im[ord[q]]&1))return;im[x]=y;used|=1ull<<y;go(i+1);used&=~(1ull<<y);im[x]=-1;};
  if(i==0)for(int y=0;y<V;y++)tr(y);else for(int k=0;k<3;k++)tr(g.a[im[par[i]]][k]);};
 go(0);return cnt;}
int main(int c,char**v){V=atoi(v[1]);int T=atoi(v[2]);bip=atoi(v[3]);int D=atoi(v[4]);
 W r;memset(&r.g,0,sizeof(G));for(int i=1;i<=3;i++)r.add(0,i);for(int i=4;i<10;i++)r.add(i,1+(i-4)/2);for(int i=10;i<22;i++)r.add(i,4+(i-10)/2);
 int nblack=V/2-7,nwhite=V/2-15;if(bip){blackmask=1;for(int i=4;i<10;i++)blackmask|=1ull<<i;for(int i=0;i<nblack;i++)blackmask|=1ull<<(22+i);whitemask=((1ull<<V)-1)&~blackmask;}
 vector<G>gs{r.g};vector<u128>ws{1};u64 pre=0;
 for(int lev=0;lev<D;lev++){ vector<vector<G>>og(T);vector<vector<u128>>owt(T);vector<thread>th;atomic<size_t>nx{0};atomic<u64>nn{0};
  for(int t=0;t<T;t++)th.emplace_back([&,t]{W w;w.out=&og[t];w.ow=&owt[t];w.splitDepth=1;size_t i;while((i=nx++)<gs.size()){w.g=gs[i];w.rec(ws[i],0);}if(w.m.size())abort();nn+=w.nodes;});
  for(auto&t:th)t.join();pre+=nn;
  vector<G>ng;vector<u128>nw;vector<vector<u64>>nc;unordered_map<u64,vector<int>>H;
  for(int t=0;t<T;t++)for(size_t i=0;i<og[t].size();i++){vector<u64>cl;colours(og[t][i],cl);u64 h=0;for(auto x:cl)h+=mix(x);bool f=false;for(int j:H[h])if(iso(og[t][i],cl,ng[j],nc[j])){nw[j]+=owt[t][i];f=true;break;}
   if(!f){H[h].push_back(ng.size());ng.push_back(og[t][i]);nw.push_back(owt[t][i]);nc.push_back(cl);}}
  gs.swap(ng);ws.swap(nw);fprintf(stderr,"level %d: %zu\n",lev+1,gs.size());}
 mt19937 rg(1);{vector<int>p(gs.size());iota(p.begin(),p.end(),0);shuffle(p.begin(),p.end(),rg);vector<G>a;vector<u128>b;for(int i:p){a.push_back(gs[i]);b.push_back(ws[i]);}gs.swap(a);ws.swap(b);}
 atomic<size_t> nx{0};vector<W> wk(T);vector<thread>th;
 for(int t=0;t<T;t++)th.emplace_back([&,t]{size_t i;while((i=nx++)<gs.size()){wk[t].g=gs[i];wk[t].rec(ws[i],1000);}});
 for(auto&t:th)t.join();
 map<u64,Rec> m;u64 nodes=pre;for(auto&w:wk){nodes+=w.nodes;for(auto&p:w.m){auto it=m.find(p.first);if(it==m.end())m[p.first]=p.second;else{it->second.w+=p.second.w;it->second.n+=p.second.n;}}}
 for(auto&p:r.m)abort();
 u128 fact=1;if(!bip)for(int i=2;i<=V-22;i++)fact*=i;else{for(int i=2;i<=nblack;i++)fact*=i;for(int i=2;i<=nwhite;i++)fact*=i;}u128 tot=0;u64 sol=0;bool ok=true;map<long,int>H;
 for(auto&p:m){Rec&R=p.second;u64 a=autg(R.g);u128 mass=fact*V*3072;if(mass%a||mass/a!=R.w){ok=false;fprintf(stderr,"MASS MISMATCH\n");}
  sol+=R.n;tot+=R.w;
  // bipartite
  vector<int>col(V,-1);vector<int>q{0};col[0]=0;bool b=true;for(size_t i=0;i<q.size();i++)for(int k=0;k<3;k++){int y=R.g.a[q[i]][k];if(col[y]<0){col[y]=!col[q[i]];q.push_back(y);}else if(col[y]==col[q[i]])b=false;}
  long t8=0;for(int i=0;i<V;i++){long x[48]={0},y[48];x[i]=1;for(int s=0;s<4;s++){for(int j=0;j<V;j++)y[j]=x[R.g.a[j][0]]+x[R.g.a[j][1]]+x[R.g.a[j][2]];memcpy(x,y,sizeof x);}for(int j=0;j<V;j++)t8+=x[j]*x[j];}
  long c8=(t8-543L*V)/16;if(b)H[c8]++;
  printf("%d %ld %llu",(int)b,c8,(unsigned long long)a);for(int i=0;i<V;i++)for(int k=0;k<3;k++)if(R.g.a[i][k]>i)printf(" %d-%d",i,R.g.a[i][k]);printf("\n");}
 int nb=0;for(auto&h:H)nb+=h.second;
 fprintf(stderr,"V=%d classes=%zu bip=%d solutions=%llu nodes=%llu massok=%d; bip c8 hist:",V,m.size(),nb,(unsigned long long)sol,(unsigned long long)nodes,(int)ok);
 for(auto&h:H)fprintf(stderr," %ld:%d",h.first,h.second);fprintf(stderr,"\n");}
