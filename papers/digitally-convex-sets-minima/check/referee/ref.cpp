// Independent referee program. Raw definition everywhere: S convex iff no v outside S has N[v] subset N[S].
#include <bits/stdc++.h>
using namespace std; typedef vector<unsigned> G; typedef long long ll;
static int n_(const G&g){return g.size();}
ll raw(const G&g){int n=g.size();ll c=0;vector<unsigned>U(1u<<n);U[0]=0;
 for(unsigned S=0;S<(1u<<n);S++){ if(S)U[S]=U[S&(S-1)]|g[__builtin_ctz(S)];
  unsigned o=~U[S];bool ok=true;for(int v=0;v<n&&ok;v++)if(!(S>>v&1)&&!(g[v]&o))ok=false;c+=ok;}return c;}
G add(G g,unsigned nb){int n=g.size();for(int i=0;i<n;i++)if(nb>>i&1)g[i]|=1u<<n;g.push_back(nb|1u<<n);return g;}
// canonical form: refinement + individualisation, one branch per twin class
struct Canon{const G&g;int n;vector<unsigned>best;bool has=false;
 Canon(const G&g):g(g),n(g.size()){vector<int>c(n,0);rec(c);}
 void refine(vector<int>&c){while(true){vector<pair<vector<int>,int>>k(n);for(int v=0;v<n;v++){vector<int>s;for(int u=0;u<n;u++)if(u!=v&&(g[v]>>u&1))s.push_back(c[u]);sort(s.begin(),s.end());s.insert(s.begin(),c[v]);k[v]={s,v};}
   sort(k.begin(),k.end());vector<int>d(n);int r=0;for(int i=0;i<n;i++){if(i&&k[i].first!=k[i-1].first)r=i;d[k[i].second]=r;}if(d==c)return;c=d;}}
 void rec(vector<int>c){refine(c);vector<int>cnt(n,0);for(int x:c)cnt[x]++;int t=-1;for(int i=0;i<n;i++)if(cnt[i]>1){t=i;break;}
  if(t<0){vector<unsigned>m(n,0);for(int v=0;v<n;v++)for(int u=0;u<n;u++)if(g[v]>>u&1)m[c[v]]|=1u<<c[u];if(!has||m<best){best=m;has=true;}return;}
  vector<int>done;for(int v=0;v<n;v++)if(c[v]==t){bool tw=false;for(int u:done){unsigned M=~((1u<<u)|(1u<<v));if((g[u]&M)==(g[v]&M)){tw=true;break;}}if(tw)continue;done.push_back(v);
   vector<int>d=c;for(int u=0;u<n;u++)if(u!=v&&c[u]==t)d[u]=t+1;rec(d);}}};
G canon(const G&g){return Canon(g).best;}
void cliques(const G&g,int k,unsigned cur,unsigned cand,vector<unsigned>&o){if(!k){o.push_back(cur);return;}while(cand){int v=__builtin_ctz(cand);cand&=cand-1;cliques(g,k-1,cur|1u<<v,cand&g[v],o);}}
vector<unsigned> kcl(const G&g,int k){vector<unsigned>o;cliques(g,k,0,(1u<<g.size())-1,o);return o;}
vector<set<G>> ktrees(int k,int N){vector<set<G>>L(N+1);if(N<k+1)return L;G g(k+1,(1u<<(k+1))-1);L[k+1].insert(g);
 for(int n=k+1;n<N;n++)for(auto&h:L[n])for(unsigned c:kcl(h,k))L[n+1].insert(canon(add(h,c)));return L;}
bool conn(const G&g,unsigned S){if(!S)return true;unsigned r=S&-S,p=0;while(r!=p){p=r;for(int v=0;v<(int)g.size();v++)if(r>>v&1)r|=g[v]&S;}return r==S;}
ll F(int b){return b%2?2*(1LL<<((b+1)/2))-2:3*(1LL<<(b/2))-2;}
// number of blocks in block graph: maximal cliques; check separately that it is a block graph by cut structure
vector<unsigned> maxcl(const G&g){int n=g.size();vector<unsigned>r;for(unsigned S=1;S<(1u<<n);S++){unsigned c=~0u;for(int v=0;v<n;v++)if(S>>v&1)c&=g[v];if((c&S)==S&&!(c&~S&((1u<<n)-1)))r.push_back(S);}return r;}
G arms(int k,vector<int>L){G g(k,(1u<<k)-1);int q=k+1;for(int m:L){unsigned prev=0;for(int h=1;h<=m;h++){unsigned nb=prev|((1u<<(q-h))-1);prev|=1u<<g.size();g=add(g,nb);}}return g;}
G spider(int k,int n){vector<int>L((n-k)/(k+1),k+1);if((n-k)%(k+1))L.push_back((n-k)%(k+1));return arms(k,L);}
set<G> blockConnected(int N,vector<set<G>>&L){L.assign(N+1,{});L[1].insert(G{1});for(int n=1;n<=N;n++)for(auto&h:L[n])for(int m=1;n+m<=N;m++)for(int v=0;v<n;v++){G g=h;unsigned nb=1u<<v;for(int i=0;i<m;i++){int id=g.size();g=add(g,nb);nb|=1u<<id;}L[n+m].insert(canon(g));}return {};}
G disj(const G&a,const G&b){G g=a;int n=a.size();for(unsigned x:b)g.push_back(x<<n);return g;}
// predicted minimiser test, directly from the statement
bool shape(const G&g){int n=g.size();auto C=maxcl(g);int b=C.size();unsigned V=(1u<<n)-1;if(!conn(g,V))return b==2&&1;if(b<=2)return true;
 for(int z=0;z<n;z++){int s=0,h=0;bool ok=true;unsigned seen=1u<<z;vector<unsigned>rest;
  for(unsigned c:C)if(c>>z&1){unsigned o=c&~(1u<<z);seen|=c;vector<unsigned>at;for(unsigned d:C)if(d!=c&&(d&o))at.push_back(d);
    if(at.empty())s++;else{if(__builtin_popcount(c)!=2||at.size()!=1){ok=false;break;}unsigned d=at[0];if(d>>z&1){ok=false;break;}unsigned e=d&~o;for(unsigned f:C)if(f!=d&&(f&e))ok=false;seen|=d;h++;}}
  if(ok&&seen==V&&s<=2&&s+2*h==b)return true;}
 return false;}
int main(int c,char**a){string m=a[1];
 if(m=="ktree"){int k=atoi(a[2]),N=atoi(a[3]);auto L=ktrees(k,N);for(int n=k+1;n<=N;n++){int l=n/(k+1),p=n%(k+1);ll B=(ll)(k+1+p)*(1LL<<l)-2*k,mn=1LL<<40;int eq=0;for(auto&g:L[n]){ll d=raw(g);mn=min(mn,d);eq+=d==B;}
   G s=spider(k,n);bool in=L[n].count(canon(s));printf("k=%d n=%d l=%d p=%d types=%zu bound=%lld min=%lld minimisers=%d spider=%lld isKtree=%d %s\n",k,n,l,p,L[n].size(),B,mn,eq,raw(s),in,(mn==B&&raw(s)==B&&in)?"OK":"BAD");fflush(stdout);}}
 if(m=="arms"){int K=atoi(a[2]),N=atoi(a[3]);for(int k=1;k<=K;k++){ll cnt=0,bad=0;int q=k+1;function<void(vector<int>,int)>r=[&](vector<int>L,int left){if(L.size()){G g=arms(k,L);int n=g.size();ll d=raw(g),D=-2*k;vector<int>ah(q+1,0);for(int h=1;h<=q;h++){for(int x:L)ah[h]+=x>=h;D+=(h==1?1:2)*(1LL<<ah[h]);}
     int l=n/q,p=n%q;ll B=(ll)(q+p)*(1LL<<l)-2*k;multiset<int>M(L.begin(),L.end()),R1,R2;for(int i=0;i<l-1;i++){R1.insert(q);R2.insert(q);}R1.insert(p+1);if(p){R2.insert(p);R2.insert(1);}bool pred=M==R1||(p&&M==R2);cnt++;if(d!=D||(d==B)!=pred||d<B){bad++;printf("BAD k%d n%d d%lld D%lld\n",k,n,d,D);}}
     int mx=L.empty()?q:L.back();for(int x=1;x<=min(mx,left);x++){auto M=L;M.push_back(x);r(M,left-x);}};r({},N-k);printf("arms k=%d lists=%lld bad=%lld\n",k,cnt,bad);}}
 if(m=="block"){int N=atoi(a[2]),ND=atoi(a[3]);vector<set<G>>L;blockConnected(N,L);map<int,array<ll,4>>T;ll bad=0;
  auto test=[&](const G&g,int blocks){auto C=maxcl(g);if((int)C.size()!=blocks&&blocks>=0){puts("BLOCKCOUNT");bad++;}int b=C.size();ll d=raw(g);auto&t=T[b];if(!t[0])t[1]=1LL<<40;t[0]++;t[1]=min(t[1],d);t[2]+=d==F(b);bool s=shape(g);t[3]+=s;if(d<F(b)||(d==F(b))!=s){bad++;printf("BAD b=%d d=%lld F=%lld shape=%d\n",b,d,F(b),s);}};
  for(int n=1;n<=N;n++){printf("connected n=%d types=%zu\n",n,L[n].size());for(auto&g:L[n])test(g,-1);}
  puts("connected: b types min f(b) equality shape");for(auto&[b,t]:T)printf("%d %lld %lld %lld %lld %lld\n",b,t[0],t[1],F(b),t[2],t[3]);T.clear();
  vector<G>all;for(int n=1;n<ND;n++)for(auto&g:L[n])all.push_back(g);ll cnt=0;function<void(G,int,int)>r=[&](G g,int comps,int i){if(comps>=2){cnt++;test(g,-1);}for(int j=i;j<(int)all.size();j++){if(g.size()+all[j].size()>(size_t)ND)break;r(disj(g,all[j]),comps+1,j);}};r({},0,0);
  printf("disconnected up to n=%d types=%lld\n",ND,cnt);for(auto&[b,t]:T)printf("%d %lld %lld %lld %lld %lld\n",b,t[0],t[1],F(b),t[2],t[3]);printf("bad=%lld\n",bad);}
 if(m=="local"){int N=atoi(a[2]);auto L=ktrees(2,N);const char*nm[]={"3.12deg2","3.12deg3","3.13G7","3.13G7'","3.13G7''","3.14G8","3.14G8'fig","3.14G8'txt"};
  for(int n=4;n<=N;n++){map<pair<int,int>,array<ll,3>>T; // (type, pattern on w,y,z)-> tests,fails,min excess
   auto rec=[&](int t,int pat,ll ex){auto&e=T[{t,pat}];if(!e[0])e[2]=1<<30;e[0]++;e[1]+=ex<4;e[2]=min(e[2],ex);};
   for(auto&g:L[n]){ll D=raw(g);auto A=[&](G h,initializer_list<pair<int,int>>E){for(auto[u,v]:E){assert(h[u]>>v&1);h=add(h,1u<<u|1u<<v);}return h;};
    for(int x=0;x<n;x++){unsigned nb=g[x]&~(1u<<x);int dx=__builtin_popcount(nb);
     if(dx==2)for(int y=0;y<n;y++)if(nb>>y&1){int z=__builtin_ctz(nb&~(1u<<y));rec(0,0,raw(A(g,{{x,y},{y,n},{x,z}}))-2*D);}
     if(dx>=3)for(int w=0;w<n;w++)if(nb>>w&1)for(int y=0;y<n;y++)if(y!=w&&(nb>>y&1))for(int z=0;z<n;z++)if(z!=w&&z!=y&&(nb>>z&1)){
       int pat=(g[y]>>z&1)*100+(g[w]>>z&1)*10+(g[w]>>y&1);
       if(dx==3&&!(g[y]>>z&1))rec(1,pat,raw(A(g,{{x,y},{y,n},{x,z}}))-2*D);
       if(n<5)continue;
       if(__builtin_popcount(g[w])==3&&(g[w]>>z&1)){rec(2,pat,raw(A(g,{{x,y},{y,n},{w,z}}))-2*D);rec(3,pat,raw(A(g,{{x,y},{x,n},{w,z}}))-2*D);rec(4,pat,raw(A(g,{{x,y},{x,n},{w,x}}))-2*D);}
       rec(5,pat,raw(A(g,{{x,y},{x,z},{x,w}}))-2*D);
       G h=A(g,{{x,y}});ll H=raw(h);rec(6,pat,raw(A(h,{{n,y},{x,z},{x,w}}))-2*H);rec(7,pat,raw(A(h,{{n,y},{x,z},{x,z}}))-2*H);}}}
   for(auto&[k,e]:T)printf("base n=%d %-11s pat(yz,wz,wy)=%03d tests=%lld fails=%lld minexcess=%lld\n",n,nm[k.first],k.second,e[0],e[1],e[2]);fflush(stdout);}}
 if(m=="table"){struct R{int t;vector<int>h;int x,w,y,z;ll b,r;};vector<R>Q={{1,{12,23,24},1,2,3,0,10,20},{2,{12,12},1,0,3,2,8,16},{3,{12,12,24,23,02,27,01},1,9,2,0,42,86},{4,{12,12,12,25,24},1,0,3,2,22,46},{5,{12,12,12},1,0,3,4,16,30},{5,{12,12,24,25,26},1,0,3,2,28,58},{6,{12,12},1,0,2,3,16,24},{6,{12,12,12,25,24,23,28},1,0,3,2,66,134},{7,{12,12,12,25,24,23,28},1,4,3,0,66,134}};
  for(auto&r:Q){G g(3,7);auto ad=[&](int u,int v){if(!(g[u]>>v&1)){puts("NONEDGE");exit(1);}g=add(g,1u<<u|1u<<v);};for(int e:r.h)ad(e/10,e%10);int n=g.size();auto E=[&](int u,int v){return (int)(g[u]>>v&1);};auto dg=[&](int v){return __builtin_popcount(g[v])-1;};
   printf("t%d n=%d dx=%d dw=%d xw%d xy%d xz%d yz%d wz%d wy%d ",r.t,n,dg(r.x),dg(r.w),E(r.x,r.w),E(r.x,r.y),E(r.x,r.z),E(r.y,r.z),E(r.w,r.z),E(r.w,r.y));
   if(r.t>=6)ad(r.x,r.y);ll B=raw(g);int u=n,m=g.size();
   switch(r.t){case 1:ad(r.x,r.y);ad(m,r.y);ad(r.x,r.z);break;case 2:ad(r.x,r.y);ad(m,r.y);ad(r.w,r.z);break;case 3:ad(r.x,r.y);ad(m,r.x);ad(r.w,r.z);break;case 4:ad(r.x,r.y);ad(m,r.x);ad(r.w,r.x);break;case 5:ad(r.x,r.y);ad(r.x,r.z);ad(r.x,r.w);break;case 6:ad(u,r.y);ad(r.x,r.z);ad(r.x,r.w);break;case 7:ad(u,r.y);ad(r.x,r.z);ad(r.x,r.z);}
   ll D=raw(g);printf("base=%lld result=%lld required=%lld %s\n",B,D,2*B+4,B==r.b&&D==r.r&&D<2*B+4?"matches,fails conj":"MISMATCH");}}
 if(m=="text"){int N=atoi(a[2]);auto L=ktrees(2,N);for(int n=5;n<=N;n++){ll T[2]={0,0},B[2]={0,0},M[2]={999,999};map<vector<int>,int>dummy;bool shown[2]={0,0};
  // text reading of G'8: u on xy, a on uy, b and c both on xz; split by whether yz is an edge
  for(auto&g:L[n])for(int x=0;x<n;x++)if(__builtin_popcount(g[x])>=4)for(int y=0;y<n;y++)if(y!=x&&(g[x]>>y&1)){G h=add(g,1u<<x|1u<<y);ll H=-1;for(int z=0;z<n;z++)if(z!=x&&z!=y&&(g[x]>>z&1)){int e=g[y]>>z&1;if(!e&&n>10)continue;if(H<0)H=raw(h);G r=add(add(add(h,1u<<n|1u<<y),1u<<x|1u<<z),1u<<x|1u<<z);ll d=raw(r)-2*H;T[e]++;B[e]+=d<4;M[e]=min(M[e],d);if(d<4&&!shown[e]){shown[e]=1;printf("witness yz=%d x%d y%d z%d base%lld result%lld masks",e,x,y,z,H,raw(r));for(unsigned q:g)printf(" %u",q);puts("");}}}
  for(int e=0;e<2;e++)printf("text n=%d yz=%d tests=%lld fails=%lld minexcess=%lld\n",n,e,T[e],B[e],M[e]);fflush(stdout);}}
 if(m=="kempe"){int N=atoi(a[2]);ll cols=0,bad=0,eqt=0,mp=0; // all labelled graphs, all proper colourings with q>=1
  for(int n=1;n<=N;n++){int E=n*(n-1)/2;for(ll mk=0;mk<(1LL<<E);mk++){G g(n);int t=0;for(int i=0;i<n;i++)g[i]=1u<<i;for(int i=0;i<n;i++)for(int j=0;j<i;j++,t++)if(mk>>t&1){g[i]|=1u<<j;g[j]|=1u<<i;}
   ll D=-1;vector<unsigned>cl;function<void(int)>r=[&](int v){if(v==n){int q=cl.size();for(int i=0;i<q;i++)for(int j=0;j<i;j++)if(!conn(g,cl[i]|cl[j]))return;cols++;if(D<0)D=raw(g);ll f=2;int mn=99,mx=0;for(unsigned c:cl){int s=__builtin_popcount(c);f+=(1LL<<s)-2;mn=min(mn,s);mx=max(mx,s);}int l=n/q,p=n%q;ll B=(ll)(q+p)*(1LL<<l)-2*(q-1);if(D<f||f<B||((f==B)!=(mx-mn<=1)))bad++;
     // clique hypothesis and condition 2 (all X, not trimmed; plus trimmed)
     auto K=kcl(g,q);bool hyp=true;for(int i=0;i<n&&hyp;i++)for(int j=0;j<=i&&hyp;j++)if(g[i]>>j&1){bool ok=false;for(unsigned c:K)if((c>>i&1)&&(c>>j&1)){ok=true;break;}hyp=ok;}
     if(hyp){eqt++;bool c2=true;unsigned V=(1u<<n)-1;for(unsigned X=1;X<=V&&c2;X++)if(__builtin_popcount(X)<=q){unsigned U=0;for(int i=0;i<n;i++)if(X>>i&1)U|=g[i];for(unsigned Y=V&~U;Y&&c2;Y=(Y-1)&(V&~U))if(__builtin_popcount(Y)<=q){int miss=0;for(unsigned c:cl){bool f=false;for(int i=0;i<n;i++)if((c>>i&1)&&(g[i]&~(1u<<i)&X)&&(g[i]&~(1u<<i)&Y))f=true;miss+=!f;}if(!miss)c2=false;}}
       if((D==f)!=c2||((D==B)!=(c2&&mx-mn<=1)))bad++;}return;}
     for(size_t i=0;i<cl.size();i++)if(!(cl[i]&g[v])){cl[i]|=1u<<v;r(v+1);cl[i]&=~(1u<<v);}cl.push_back(1u<<v);r(v+1);cl.pop_back();};r(0);}
   printf("kempe n<=%d colourings=%lld clique-hyp=%lld bad=%lld\n",n,cols,eqt,bad);fflush(stdout);}}
}
