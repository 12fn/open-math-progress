// referee: exact chi of the segment disjointness graph for ALL abstract order types with n<=9,
// and for explicit point sets (argv[1]=="pts", reads n then coordinates).
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef __int128 LL;
int n; signed char X[12][12][12];
int eid[12][12]; int E; u64 adj[70]; vector<u64> mis; int maxsz;
void setX(int a,int b,int c,int s){X[a][b][c]=X[b][c][a]=X[c][a][b]=s;X[b][a][c]=X[a][c][b]=X[c][b][a]=-s;}
void bk(u64 R,u64 P,u64 Q){ if(!P){ if(!Q) {mis.push_back(R);maxsz=max(maxsz,__builtin_popcountll(R));} return;}
  int best=-1,bv=0; for(u64 t=P|Q;t;t&=t-1){int v=__builtin_ctzll(t);int c=__builtin_popcountll(P&adj[v]);if(c>best)best=c,bv=v;}
  for(u64 t=P&~adj[bv];t;t&=t-1){int v=__builtin_ctzll(t);bk(R|1ull<<v,P&adj[v],Q&adj[v]);P&=~(1ull<<v);Q|=1ull<<v;}}
void prep(){E=0;vector<pair<int,int>>e;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){e.push_back({i,j});E++;}
  for(int i=0;i<E;i++){adj[i]=0;for(int j=0;j<E;j++)if(i!=j){auto[a,b]=e[i];auto[c,d]=e[j];
    bool m=(a==c||a==d||b==c||b==d)||(X[a][b][c]!=X[a][b][d]&&X[c][d][a]!=X[c][d][b]); if(m)adj[i]|=1ull<<j;}}
  mis.clear();maxsz=0;bk(0,(1ull<<E)-1,0);}
bool cover(u64 U,int k,vector<u64>*w){ if(!U)return true; if(__builtin_popcountll(U)>k*maxsz)return false;
  // branch on the uncovered segment lying in fewest maximal thrackles
  static thread_local int cnt[70]; int c2[70]={0}; int best=0;
  int bound[1]; (void)bound;
  for(u64 m:mis){u64 t=m&U;int p=__builtin_popcountll(t);best=max(best,p);for(;t;t&=t-1)c2[__builtin_ctzll(t)]++;}
  if(__builtin_popcountll(U)>k*best)return false;
  int bv=-1;for(u64 t=U;t;t&=t-1){int v=__builtin_ctzll(t);if(bv<0||c2[v]<c2[bv])bv=v;}
  int need=__builtin_popcountll(U)-(k-1)*best; vector<pair<int,u64>>c;
  for(u64 m:mis)if(m>>bv&1){int p=__builtin_popcountll(m&U);if(p>=need)c.push_back({-p,m});}
  sort(c.begin(),c.end()); vector<u64> done;
  for(auto&[p,m]:c){u64 r=m&U;bool dom=false;for(u64 d:done)if((r&~d)==0){dom=true;break;} if(dom)continue;done.push_back(r);
    if(w)w->push_back(m&U); if(cover(U&~m,k-1,w))return true; if(w)w->pop_back();}
  return false;}
bool colourable(int k,vector<u64>*w=0){return cover((1ull<<E)-1,k,w);}
int sof(int m){int s=0;while((s+1)*(s+2)/2<=m)s++;return s;}
int maxconv(){ // largest S all of whose 4-subsets are convex
  int best=min(n,3); static bool cv[12][12][12][12];
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++)for(int d=c+1;d<n;d++){
    // non convex iff some point inside triangle of other three
    int q[4]={a,b,c,d};bool in=false;for(int i=0;i<4;i++){int p=q[i],r[3],z=0;for(int j=0;j<4;j++)if(j!=i)r[z++]=q[j];
      if(X[r[0]][r[1]][p]==X[r[1]][r[2]][p]&&X[r[1]][r[2]][p]==X[r[2]][r[0]][p])in=true;} cv[a][b][c][d]=!in;}
  for(int M=0;M<1<<n;M++){int pc=__builtin_popcount(M);if(pc<=best)continue;int v[12],z=0;for(int i=0;i<n;i++)if(M>>i&1)v[z++]=i;bool ok=true;
    for(int a=0;a<z&&ok;a++)for(int b=a+1;b<z&&ok;b++)for(int c=b+1;c<z&&ok;c++)for(int d=c+1;d<z;d++)if(!cv[v[a]][v[b]][v[c]][v[d]]){ok=false;break;}
    if(ok)best=pc;}
  return best;}
// enumeration: point 0 extreme, rest sorted radially => X(0,j,k)=+, rest = signotope on 1..n-1
typedef pair<u64,u64> K; struct H{size_t operator()(const K&k)const{return k.first*0x9E3779B97F4A7C15ull^k.second*0xC2B2AE3D27D4EB4Full;}};
unordered_set<K,H> seen; map<array<int,3>,long> stat; long labelled=0,counter=0; 
K canon(){K best={~0ull,~0ull};
  for(int o=1;o>=-1;o-=2)for(int h=0;h<n;h++){ // h on hull? exists first f with X(h,f,j)*o=+ all j
    for(int f=0;f<n;f++)if(f!=h){bool ok=true;for(int j=0;j<n;j++)if(j!=h&&j!=f&&X[h][f][j]*o<0){ok=false;break;} if(!ok)continue;
      int L[12];int z=0;L[z++]=h;for(int j=0;j<n;j++)if(j!=h)L[z++]=j; sort(L+1,L+n,[&](int a,int b){return a!=b&&X[h][a][b]*o>0;});
      K k={0,0};int c=0;for(int a=1;a<n;a++)for(int b=a+1;b<n;b++)for(int d=b+1;d<n;d++){if(X[L[a]][L[b]][L[d]]*o>0){if(c<64)k.first|=1ull<<c;else k.second|=1ull<<(c-64);}c++;}
      best=min(best,k);}}
  return best;}
void leaf(){labelled++;if(!seen.insert(canon()).second)return; int m=maxconv(),pred=n-sof(m),conv=n-sof(n);prep();
  int chi=pred; while(chi>0&&colourable(chi-1))chi--; 
  if(!colourable(pred)){puts("UPPER BOUND FAILS?!");}
  stat[{m,pred,chi}]++; if(chi<pred){counter++; if(counter<=3)printf("COUNTEREXAMPLE n=%d m=%d chi=%d pred=%d\n",n,m,chi,pred);} if(chi<conv)printf("BELOW CONVEX n=%d chi=%d\n",n,chi);}
vector<array<int,3>> tri;
void rec(size_t i){ if(i==tri.size()){leaf();return;} auto[a,b,c]=tri[i];
  for(int s=1;s>=-1;s-=2){setX(a,b,c,s);bool ok=true; // quads completed: those p<a.. ordering tri by (c,b,a): check quads whose last triple is this
    // triples ordered by max c, then b, then a. quad {p<q<r<t}: lexicographic triples pqr,pqt,prt,qrt at most one sign change; complete when qrt set (c=t,b=r,a=q)
    for(int p=1;p<a&&ok;p++){int v[4]={X[p][a][b],X[p][a][c],X[p][b][c],X[a][b][c]};int ch=(v[0]!=v[1])+(v[1]!=v[2])+(v[2]!=v[3]);if(ch>1)ok=false;}
    if(ok)rec(i+1);} }
int main(int c,char**v){ if(string(v[1])=="pts"){ while(cin>>n){vector<array<long long,2>>p(n);for(auto&q:p)cin>>q[0]>>q[1];
    for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int d=b+1;d<n;d++){LL z=(LL)(p[b][0]-p[a][0])*(p[d][1]-p[a][1])-(LL)(p[b][1]-p[a][1])*(p[d][0]-p[a][0]);setX(a,b,d,z>0?1:-1);}
    prep();int m=maxconv(),pr=n-sof(m);int chi=pr;while(colourable(chi-1))chi--;printf("n=%d m=%d pred=%d chi=%d maxthrackles=%zu maxsize=%d\n",n,m,pr,chi,mis.size(),maxsz);}return 0;}
  n=atoi(v[1]);for(int k=1;k<n;k++)for(int j=1;j<n;j++)for(int a=0;a<n;a++){} 
  for(int j=1;j<n;j++)for(int k=j+1;k<n;k++)setX(0,j,k,1);
  for(int c=3;c<n;c++)for(int b=2;b<c;b++)for(int a=1;a<b;a++)tri.push_back({a,b,c});
  rec(0); printf("n=%d labelled=%ld order types=%zu counterexamples=%ld\n",n,labelled,seen.size(),counter);
  for(auto&[k,x]:stat)printf("  m=%d predicted=%d chi=%d : %ld\n",k[0],k[1],k[2],x);}
