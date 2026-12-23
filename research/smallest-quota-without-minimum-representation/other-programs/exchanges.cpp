// Method 3: exchange inequalities. Not needed for check.sh.
// Lists all nonincreasing weight sequences with weights 1..q-1 and at most ceil(q/w) copies of the weight w (Lemma 5 in PROOF.md).
// g++ -O3 -o exchanges exchanges.cpp ; ./exchanges q
// Test 1 (tight exchange): for every weight v present there are disjoint sets U,R of other players, w(U)=v-1, w(R)=q-v.
// Test 2 (propagation): least fixed point of l_i = 1 + max l(T\S), S winning, T losing, S\T={i}; if l represents the game, l is minimum.
// Test 3 (propagation with differences): also bounds d[c][a] <= x_c - x_a, from S\T={c}, and from S\T={a,b}:
//   x_a+x_b >= 1+x(T\S), c in T\S  =>  x_b >= 1+d[c][a]+l(T\S minus c), and the same for x_b-x_r.
// The rest is printed.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <map>
#include <ctime>
#include <algorithm>
using namespace std; typedef unsigned long long u64;
int q,extra=0,nmax=99; int s[256],n=0; long long all=0,t1=0,t2=0,t3=0,t4=0,triv=0,rest=0;
bool tight(){
  for(int p=0;p<n;p++){ if(p&&s[p]==s[p-1])continue; int v=s[p]; if(v==1)continue; // weight 1: nothing to show if not a dummy (tested below)
    u64 D[64]; memset(D,0,sizeof D); D[0]=1; u64 mask=(1ULL<<(q-v+1))-1;
    for(int j=0;j<n;j++)if(j!=p){int w=s[j]; for(int a=v-1;a>=0;a--){u64 z=D[a]|(D[a]<<w); if(a>=w)z|=D[a-w]; D[a]=z&mask;}}
    if(!((D[v-1]>>(q-v))&1))return false; }
  if(s[n-1]==1){ u64 A=1; for(int j=0;j<n-1;j++)A|=A<<s[j]; if(!((A>>(q-1))&1))return false; }
  return true; }
bool test(vector<vector<int>>&Wi,vector<vector<int>>&Lo,vector<int>&l,int t);
// types for tests 2, 3
int propagate(vector<int>&l,vector<int>&W,vector<int>&M){
  W.clear();M.clear(); for(int j=0;j<n;j++){if(j&&s[j]==s[j-1])M.back()++;else{W.push_back(s[j]);M.push_back(1);}}
  int t=W.size(); vector<vector<int>> Wi,Lo; vector<int> k(t,0);
  // recursion over count vectors
  struct R{ static void go(int i,int sum,int t,vector<int>&k,vector<int>&W,vector<int>&M,vector<vector<int>>&Wi,vector<vector<int>>&Lo){
    if(i==t){ if(sum>=q){for(int j=0;j<t;j++)if(k[j]&&sum-W[j]>=q)return;Wi.push_back(k);} 
      else{for(int j=0;j<t;j++)if(k[j]<M[j]&&sum+W[j]<q)return;Lo.push_back(k);} return;}
    for(int c=0;c<=M[i];c++){ if(c&&sum+(c-1)*W[i]>=q)break; k[i]=c; go(i+1,sum+c*W[i],t,k,W,M,Wi,Lo);} k[i]=0; } };
  R::go(0,0,t,k,W,M,Wi,Lo);
  // exchanges: S, T with S\T={i}: k_S[i] <= k_T[i]+1 , possible with S\T={i} iff k_S[j]<=k_T[j] (j!=i) and k_S[i]-1<=k_T[i], k_T[i]<=M[i]-1.
  // then |T\S| = k_T[j]-k_S[j] for j!=i and k_T[i]-(k_S[i]-1) for i.
  vector<pair<int,vector<int>>> E;
  for(auto&S:Wi)for(auto&T:Lo)for(int i=0;i<t;i++)if(S[i]&&T[i]<M[i]&&S[i]-1<=T[i]){bool ok=true;for(int j=0;j<t&&ok;j++)if(j!=i&&S[j]>T[j])ok=false;
    if(ok){vector<int> d(t);for(int j=0;j<t;j++)d[j]=T[j]-S[j];d[i]++;E.push_back({i,d});}}
  l.assign(t,0); bool ch=true; while(ch){ch=false; for(auto&e:E){int z=1;for(int j=0;j<t;j++)z+=e.second[j]*l[j]; if(z>l[e.first]){l[e.first]=z;ch=true;}}}
  { int r=test(Wi,Lo,l,t); if(r)return 1; }
  const int NO=-1000000; vector<vector<int>> d(t,vector<int>(t,NO));
  struct X{int a,b;vector<int> u;}; vector<X> F; // a=-1: single
  for(auto&S:Wi)for(auto&T:Lo){ int c=0,a=-1,b=-1; vector<int> u(t,0); for(int j=0;j<t;j++){int z=S[j]-T[j]; if(z>0){c+=z; if(c>2)break; if(z==2)a=b=j; else if(b<0)b=j; else a=j;} else u[j]=-z;}
    if(c>2||c<1)continue; F.push_back({a,b,u}); }
  ch=true; while(ch){ ch=false; auto up=[&](int&x,int v){if(v>x){x=v;ch=true;}};
    for(auto&e:F){ int L=1;for(int j=0;j<t;j++)L+=e.u[j]*l[j];
      if(e.a<0){ up(l[e.b],L); for(int r=0;r<t;r++)if(e.u[r])up(d[e.b][r],L-l[r]); }
      else for(int o=0;o<2;o++){ int a=o?e.b:e.a,b=o?e.a:e.b; 
        for(int c=0;c<t;c++)if(e.u[c]&&d[c][a]>NO){ int v=L-l[c]+d[c][a]; up(l[b],v); 
          for(int r=0;r<t;r++)if(e.u[r]>(r==c))up(d[b][r],v-l[r]); } } } }
  if(test(Wi,Lo,l,t))return 2;
  // Test 4: tables G[A][c] <= x_c - x(A) for multisets A of types, |A|<=3 (A empty: G = l).
  // (one part shown) S\T = A+{b}, c in T\S: x_b - x(B) >= 1 + G[A][c] + l(T\S - c - B) for every B inside T\S - c, |B|<=3.  A empty: x_b - x(B) >= 1 + l(T\S - B).
  vector<vector<int>> ms; map<vector<int>,int> id; { vector<int> z(t,0); 
    for(int sz=0;sz<=3;sz++){ struct Y{static void f(int i,int left,vector<int>&z,vector<vector<int>>&ms){int t=z.size(); if(i==t){if(!left)ms.push_back(z);return;} for(int c=0;c<=left;c++){z[i]=c;f(i+1,left-c,z,ms);} z[i]=0;}}; Y::f(0,sz,z,ms);} 
    for(int i=0;i<(int)ms.size();i++)id[ms[i]]=i; }
  vector<vector<int>> G(ms.size(),vector<int>(t,NO)); G[id[vector<int>(t,0)]]=l;
  int O=id[vector<int>(t,0)];
  struct Z{int b,A;vector<int> u;}; vector<Z> H;
  for(auto&S:Wi)for(auto&T:Lo){ vector<int> p(t,0),u(t,0); int c=0; for(int j=0;j<t;j++){int z=S[j]-T[j]; if(z>0){p[j]=z;c+=z;} else u[j]=-z;} if(c>4)continue;
    for(int b=0;b<t;b++)if(p[b]){p[b]--; H.push_back({b,id[p],u}); p[b]++;} }
  ch=true; while(ch){ ch=false; auto&L=G[O];
    auto spread=[&](int b,int v,vector<int>&u){ // x_b >= v + x(u) as a valid inequality in which u is still to be bounded
      for(int B=0;B<(int)ms.size();B++){ int w=v; bool ok=true; for(int j=0;j<t&&ok;j++){ if(ms[B][j]>u[j])ok=false; else w+=(u[j]-ms[B][j])*L[j]; } if(ok&&w>G[B][b]){G[B][b]=w;ch=true;} } };
    for(auto&e:H){ if(e.A==O){spread(e.b,1,e.u);continue;}
      // split A into nonempty parts A_1,..,A_k and use G[A_i][c_i] for distinct players c_1..c_k of T\S
      vector<int> rem=ms[e.A]; 
      auto rc=[&](auto&&self,int v)->void{ int f=-1;for(int j=0;j<t;j++)if(rem[j]){f=j;break;} if(f<0){spread(e.b,v,e.u);return;}
        for(int P=0;P<(int)ms.size();P++){ if(!ms[P][f])continue; bool ok=true;for(int j=0;j<t;j++)if(ms[P][j]>rem[j]){ok=false;break;} if(!ok)continue;
          for(int j=0;j<t;j++)rem[j]-=ms[P][j];
          for(int c=0;c<t;c++)if(e.u[c]&&G[P][c]>NO){e.u[c]--; self(self,v+G[P][c]); e.u[c]++;}
          for(int j=0;j<t;j++)rem[j]+=ms[P][j]; } };
      rc(rc,1); } }
  l=G[O]; return test(Wi,Lo,l,t)?3:0; }
bool test(vector<vector<int>>&Wi,vector<vector<int>>&Lo,vector<int>&l,int t){
  int mn=1<<30,mx=0; for(auto&S:Wi){int z=0;for(int j=0;j<t;j++)z+=S[j]*l[j];mn=min(mn,z);} for(auto&T:Lo){int z=0;for(int j=0;j<t;j++)z+=T[j]*l[j];mx=max(mx,z);}
  return mn>mx; }
void visit(){ int tot=0;for(int j=0;j<n;j++)tot+=s[j]; if(tot<q)return; all++;
  if(tight()){t1++;return;} vector<int> l,W,M; int r=propagate(l,W,M); if(r==1){t2++;return;} if(r==2){t3++;return;} if(r==3){t4++;return;}
  rest++; printf("REST q=%d n=%d [",q,n);for(int j=0;j<n;j++)printf("%d ",s[j]);printf("] bounds");for(int x:l)printf(" %d",x);puts(""); }
void go(int maxw){ if(n)visit(); if(n>=nmax)return; for(int w=maxw;w>=1;w--){ int c=0;for(int j=n-1;j>=0&&s[j]==w;j--)c++; if(c>=(q+w-1)/w+extra)continue; s[n++]=w; go(w); n--; } }
int main(int a,char**v){q=atoi(v[1]);if(a>2)extra=atoi(v[2]);if(a>3)nmax=atoi(v[3]); go(q-1);
 printf("q=%d extra=%d nmax=%d games_vectors=%lld tight=%lld propagated=%lld differences=%lld triples=%lld rest=%lld time=%.1f\n",q,extra,nmax,all,t1,t2,t3,t4,rest,(double)clock()/CLOCKS_PER_SEC);}
