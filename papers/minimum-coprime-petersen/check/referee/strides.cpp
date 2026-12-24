// Fixed strides. Everything from the graph definition.
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef vector<ll> V;
int s; V E(210),O(210); map<int,V> closedL,openL;
#define REQ(c) do{ if(!(c)){ printf("FAIL line %d s=%d: %s\n",__LINE__,s,#c); exit(1);} }while(0)
ll fl(ll a,ll b){ ll q=a/b; if((a%b)&&((a<0)!=(b<0))) q--; return q; }
// vertex (ring,i) -> 2*i+ring ; ring 0 outer v, ring 1 inner u (interleaved as in lists)
void nb(int n,int x,int*o){int r=x&1,i=x>>1,d=r?s:1;o[0]=2*((i+d)%n)+r;o[1]=2*((i-d+n)%n)+r;o[2]=2*i+1-r;}
void check(int n,const V&L){ // full graph check
  REQ((int)L.size()==2*n); ll M=2LL*n+(n%2?s:0); vector<char> seen(M+1,0); ll mx=0;
  for(ll x:L){REQ(x>=1&&x<=M&&!seen[x]);seen[x]=1;mx=max(mx,x);} REQ(mx==M);
  int o[3]; ll e=0; for(int x=0;x<2*n;x++){nb(n,x,o);REQ(o[0]!=o[1]);for(int k=0;k<3;k++){REQ(__gcd(L[x],L[o[k]])==1);e++;}} REQ(e==6LL*n);}
// generic incremental matching, ok(row,col)
template<class F> struct Match{ int m; F ok; vector<int> r2c,c2r; vector<char> vis; ll aug=0; Match(int m_,F f):m(m_),ok(f){}
 bool dfs(int r,int lim){ for(int c=0;c<=lim;c++) if(!vis[c]&&c2r[c]<0&&ok(r,c)){vis[c]=1;r2c[r]=c;c2r[c]=r;return true;}
  for(int c=0;c<=lim;c++) if(!vis[c]&&ok(r,c)){vis[c]=1;int q=c2r[c]; if(q<0||dfs(q,lim)){r2c[r]=c;c2r[c]=r;return true;}} return false;}
 bool run(bool every){ // leading squares
  r2c.assign(m,-1);c2r.assign(m,-1);
  for(int k=0;k<m;k++){ if(ok(k,k)){r2c[k]=k;c2r[k]=k;continue;}
    bool done=false; for(int q=k-1;q>=0&&!done;q--) if(ok(k,r2c[q])&&ok(q,k)){int c=r2c[q];r2c[q]=k;c2r[k]=q;r2c[k]=c;c2r[c]=k;done=true;}
    if(!done){vis.assign(m,0);aug++; if(!dfs(k,k)){ if(every) {bad=k+1;return false;} return general();}}}
  return true;} int bad=0;
 bool general(){ r2c.assign(m,-1);c2r.assign(m,-1); for(int k=0;k<m;k++){vis.assign(m,0); if(!dfs(k,m-1)){bad=k;return false;}} return true;} };
V build(int n){
  if(n<250) return closedL.at(n);
  int r=40+(n-40)%210,m=(n-r)/210; REQ(m>=1&&r>=40&&r<=249); ll C=2*r+(r%2?s:0);
  V L(2*n,0); const V&P=openL.at(r); for(int x=0;x<2*r;x++)L[x]=P[x];
  auto f=[&](ll x,ll j){return x+420*(j+1+fl(C-x,420));};
  for(int j=0;j<m;j++)for(int i=0;i<210;i++)L[2*(r+210*j+i)+(i&1)]=f(E[i],j);
  for(int i=0;i<210;i++){
    vector<array<ll,3>> N(m); V lab(m); int o[3];
    for(int j=0;j<m;j++){lab[j]=f(O[i],j);int x=2*(r+210*j+i)+1-(i&1);nb(n,x,o);for(int k=0;k<3;k++){N[j][k]=L[o[k]];REQ(N[j][k]>0);}}
    auto ok=[&](int a,int b){return __gcd(N[a][0],lab[b])==1&&__gcd(N[a][1],lab[b])==1&&__gcd(N[a][2],lab[b])==1;};
    Match<decltype(ok)> M(m,ok); if(!M.run(false)){printf("NO MATCHING s=%d n=%d i=%d\n",s,n,i);exit(1);}
    for(int j=0;j<m;j++)L[2*(r+210*j+i)+1-(i&1)]=lab[M.r2c[j]];
  } return L;}
int main(int c,char**v){ s=atoi(v[1]); string mode=v[2]; { ifstream f("s"+to_string(s)+".dat"); for(auto&x:E)f>>x; for(auto&x:O)f>>x;
  for(int n=2*s+1;n<250;n++){V a(2*n);for(auto&x:a)f>>x;closedL[n]=a;} for(int r=40;r<250;r++){V a(2*r);for(auto&x:a)f>>x;openL[r]=a;} REQ(!!f); }
 if(mode=="proof"){
  for(auto&p:closedL)check(p.first,p.second); printf("s=%d closed n=%d..249 ok\n",s,2*s+1);
  set<ll> e(E.begin(),E.end()),o(O.begin(),O.end()); REQ(e.size()==210&&o.size()==210); for(ll x:e)REQ(x%2==0&&x>=1&&x<=420); for(ll x:o)REQ(x%2==1&&x>=1&&x<=420);
  auto base=[&](int ring,int i){return (ring==(i&1))?E[i]:O[i];};
  for(int i=0;i<210;i++)for(int ring=0;ring<2;ring++){int d=ring?s:1; REQ(__gcd(__gcd(base(ring,i),base(ring,(i+d)%210)),210LL)==1); REQ(__gcd(__gcd(base(0,i),base(1,i)),210LL)==1);}
  auto smooth=[](ll x){for(int p:{2,3,5,7})while(x%p==0)x/=p;return x==1;};
  for(auto&pr:openL){int r=pr.first;const V&P=pr.second;ll C=2*r+(r%2?s:0);set<ll>q(P.begin(),P.end());REQ((int)q.size()==2*r&&*q.begin()>=1&&*q.rbegin()<=C);
   for(int i=0;i<r;i++){REQ(__gcd(P[2*i],P[2*i+1])==1);for(int g=0;g<2;g++){int d=g?s:1;if(i+d<r)REQ(__gcd(P[2*i+g],P[2*(i+d)+g])==1);}}
   for(int g=0;g<2;g++){int d=g?s:1;for(int k=0;k<d;k++){ // right end column r-d+k -> strip local k ; strip local 210-d+k -> prefix k
      ll a=P[2*(r-d+k)+g],b=P[2*k+g];REQ(smooth(a)&&smooth(b));REQ(__gcd(__gcd(a,base(g,k)),210LL)==1);REQ(__gcd(__gcd(b,base(g,210-d+k)),210LL)==1);
      REQ(__gcd(base(g,k),105LL)==1); REQ(__gcd(base(g,210-d+k),105LL)==1);}}}
  puts(" base, prefixes, joins ok");
  // finite matching claims m<=511 (nested, stronger) for all tuples
  ll tup=0,aug=0; set<ll> Cs; for(int r=40;r<250;r++)Cs.insert(2*r+(r%2?s:0)); const int MM=640;
  for(int i=0;i<210;i++){int d=(i&1)?1:s; set<array<ll,4>> T; int t[3]={i,i-d,i+d};
   for(ll C:Cs){auto st=[&](ll x){return x+420*(1+fl(C-x,420));};array<ll,4>a;a[0]=st(O[i]);REQ(a[0]>C&&a[0]<=C+420);
     for(int k=0;k<3;k++){ll z=fl(t[k],210);a[k+1]=st(E[t[k]-210*z])+420*z;}T.insert(a);}
   tup+=T.size();
   for(auto&a:T){auto ok=[&](int j,int l){ll x=a[0]+420*l;for(int k=0;k<3;k++){ll z=fl(t[k],210);if(j+z<0)continue;if(__gcd(x,a[k+1]+420LL*j)!=1)return false;}return true;};
     Match<decltype(ok)>M(MM,ok);if(!M.run(true)){printf("nested fail s=%d i=%d m=%d\n",s,i,M.bad);exit(1);}aug+=M.aug;}}
  printf(" matching all m<=%d: tuples %lld, long augmentations %lld\n",MM,tup,aug);
 } else if(mode=="range"){int a=atoi(v[3]),b=atoi(v[4]);for(int n=max(a,2*s+1);n<=b;n++)check(n,build(n));printf("s=%d n=%d..%d full ok\n",s,a,b);}
 else {mt19937 g(atoi(v[3])+s);int k=atoi(v[4]);for(int z=0;z<k;z++){int n=2101+g()%(1000000-2101);check(n,build(n));printf(" %d",n);fflush(stdout);}printf("\ns=%d random ok\n",s);}
}
