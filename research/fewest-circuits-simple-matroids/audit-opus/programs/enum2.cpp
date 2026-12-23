// Independent exhaustive search: all simple matroids of rank n on m points with c <= U(n,m).
// If M has no coloop, some e has c(M\e) <= c(M)(1-3/m) (every circuit has >=3 points) and M\e keeps the rank.
// So lists are complete by single-element extension (linear subclasses of hyperplanes) from the pruned list at m-1; coloops from (n-1,m-1).
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef uint32_t u32;
ll C(ll a,ll b){if(a<b||a<0)return 0;ll r=1;for(int i=0;i<b;i++)r=r*(a-i)/(i+1);return r;}
ll conj_(int n,int m){ // straight from the printed text
  if(m==n)return 0; int t=n/2; vector<int>s(t,2);
  int left=m-n-(n%2); if(left<0)return 0; for(int i=0;left>0;left--,i=(i+1)%t)s[i]++;
  ll c=0;for(int x:s)c+=C(x,3); if(n%2)c+=1+C(s[t-1]-1,2); return c;}
struct Mat{int m,n;vector<u32> circ;vector<int> inv;ll h;};
int maxm;
struct Tab{vector<unsigned char> r;};
void ranktab(const Mat&M,vector<unsigned char>&r){ // via greedy: indep test through circuits
  int m=M.m;u32 F=1u<<m;vector<unsigned char>dep(F,0);for(u32 c:M.circ)dep[c]=1;
  r.assign(F,0);
  for(u32 A=1;A<F;A++){bool d=dep[A];if(!d)for(u32 B=A;B;B&=B-1)if(dep[A&~(B&-B)]){d=true;break;}
    dep[A]=d; if(!d)r[A]=__builtin_popcount(A); else{int b=0;for(u32 B=A;B;B&=B-1)b=max(b,(int)r[A&~(B&-B)]);r[A]=b;}}}
void invar(Mat&M){int m=M.m;vector<ll>col(m,1);
  for(int it=0;it<3;it++){vector<ll>nc(m,0);for(u32 c:M.circ){unsigned long long s=__builtin_popcount(c)*1000003ull,p=1;for(u32 B=c;B;B&=B-1){ll x=col[__builtin_ctz(B)];s+=(unsigned long long)x*(x^0x9e3779b97f4a7c15ull);}
      s^=s>>29;s*=0xbf58476d1ce4e5b9ull;s^=s>>32;for(u32 B=c;B;B&=B-1)nc[__builtin_ctz(B)]+=s;}
    for(int i=0;i<m;i++){unsigned long long z=(unsigned long long)col[i]*31+nc[i];z^=z>>30;z*=0x94d049bb133111ebull;z^=z>>31;col[i]=z;}}
  M.inv.resize(m);unsigned long long h=M.circ.size();vector<ll>s=col;sort(s.begin(),s.end());for(ll x:s)h=h*1000000007ull^(unsigned long long)x;M.h=h;
  for(int i=0;i<m;i++)M.inv[i]=(int)(col[i]&0x7fffffff);}
bool iso(const Mat&A,const Mat&B){if(A.m!=B.m||A.circ.size()!=B.circ.size())return false;int m=A.m;
  unordered_set<u32>SB(B.circ.begin(),B.circ.end());
  vector<vector<u32>>by(m);for(u32 c:A.circ)by[31-__builtin_clz(c)].push_back(c);
  // count of B circuits is equal so injective map of circuits suffices
  vector<int>mp(m,-1);u32 used=0;
  function<bool(int)>go=[&](int i)->bool{if(i==m)return true;for(int j=0;j<m;j++)if(!(used>>j&1)&&A.inv[i]==B.inv[j]){mp[i]=j;bool ok=true;
      for(u32 c:by[i]){u32 d=0;for(u32 x=c;x;x&=x-1)d|=1u<<mp[__builtin_ctz(x)];if(!SB.count(d)){ok=false;break;}}
      if(ok){used|=1u<<j;if(go(i+1))return true;used&=~(1u<<j);}}return false;};
  return go(0);}
struct Store{vector<Mat>L;unordered_map<ll,vector<int>>ix;void add(Mat&M){invar(M);auto&v=ix[M.h];for(int i:v)if(iso(M,L[i]))return;v.push_back(L.size());L.push_back(M);}};
ll nodes=0;
void extend(const Mat&M,ll U,Store&out){int m=M.m,n=M.n;vector<unsigned char>r;ranktab(M,r);u32 F=1u<<m;
  vector<u32>H,G;for(u32 A=0;A<F;A++)if(r[A]==n-1||r[A]==n-2){bool fl=true;for(int i=0;i<m&&fl;i++)if(!(A>>i&1)&&r[A|1u<<i]==r[A])fl=false;if(fl)(r[A]==n-1?H:G).push_back(A);}
  int h=H.size();vector<vector<int>>gh(G.size()),hg(h);for(int g=0;g<(int)G.size();g++)for(int i=0;i<h;i++)if((G[g]&H[i])==G[g]){gh[g].push_back(i);hg[i].push_back(g);}
  vector<char>st(h,2);vector<vector<int>>ph(m);for(int i=0;i<h;i++)for(int x=0;x<m;x++)if(H[i]>>x&1)ph[x].push_back(i);
  ll old=M.circ.size();
  vector<unsigned char>down(F);
  // propagate
  function<bool(vector<int>&,vector<int>&)>prop=[&](vector<int>&q,vector<int>&tr)->bool{while(!q.empty()){int i=q.back();q.pop_back();
      for(int g:hg[i]){int in=0,ou=0;for(int j:gh[g]){if(st[j]==1)in++;else if(st[j]==0)ou++;}
        if(in>=2&&ou)return false; 
        int sz=gh[g].size();
        if(in>=2){for(int j:gh[g])if(st[j]==2){st[j]=1;tr.push_back(j);q.push_back(j);}}
        else if(in==1&&ou){for(int j:gh[g])if(st[j]==2){st[j]=0;tr.push_back(j);q.push_back(j);}}
        (void)sz;}
      if(st[i]==1)for(int x=0;x<m;x++)if(H[i]>>x&1){bool ok=false;for(int j:ph[x])if(st[j]!=1){ok=true;break;}if(!ok)return false;}}
    return true;};
  function<void(int)>rec=[&](int i){while(i<h&&st[i]!=2)i++;if(i==h){nodes++;
      fill(down.begin(),down.end(),0);for(int j=0;j<h;j++)if(st[j]==0)down[H[j]]=1;
      for(int x=0;x<m;x++)for(u32 A=0;A<F;A++)if(!(A>>x&1)&&down[A|1u<<x])down[A]=1;
      for(int x=0;x<m;x++)if(!down[1u<<x])return; 
      vector<u32>nw;for(u32 A=1;A<F;A++)if(!down[A]&&__builtin_popcount(A)<=n){bool mn=true;for(u32 B=A;B;B&=B-1)if(!down[A&~(B&-B)]){mn=false;break;}
        if(mn){nw.push_back(A|F);if(old+(ll)nw.size()>U)return;}}
      Mat N;N.m=m+1;N.n=n;N.circ=M.circ;N.circ.insert(N.circ.end(),nw.begin(),nw.end());sort(N.circ.begin(),N.circ.end());out.add(N);return;}
    for(int v=1;v>=0;v--){vector<int>tr{i},q{i};st[i]=v;if(prop(q,tr))rec(i+1);for(int j:tr)st[j]=2;}};
  rec(0);}
string desc(const Mat&M){ // components by circuits, with rank and long-line sizes
  int m=M.m;vector<int>p(m);iota(p.begin(),p.end(),0);function<int(int)>f=[&](int x){return p[x]==x?x:p[x]=f(p[x]);};
  for(u32 c:M.circ){int a=f(__builtin_ctz(c));for(u32 B=c;B;B&=B-1)p[f(__builtin_ctz(B))]=a;}
  vector<unsigned char>r;ranktab(M,r);vector<string>o;for(int i=0;i<m;i++)if(f(i)==i){u32 S=0;for(int j=0;j<m;j++)if(f(j)==i)S|=1u<<j;int v=__builtin_popcount(S),rk=r[S];ll c=0;for(u32 q:M.circ)if((q&S)==q)c++;
    if(rk==1)o.push_back("coloop");else if(rk==2)o.push_back("L"+to_string(v));else{map<u32,int>ln;for(int a=0;a<m;a++)for(int b=a+1;b<m;b++)if((S>>a&1)&&(S>>b&1)){u32 A=1u<<a|1u<<b;for(int x=0;x<m;x++)if(r[A|1u<<x]==2)A|=1u<<x;ln[A]=__builtin_popcount(A);}
      map<int,int>ct;for(auto&e:ln)if(e.second>2)ct[e.second]++;string s="[r"+to_string(rk)+" v"+to_string(v)+" c"+to_string(c)+" lines";for(auto&e:ct)s+=" "+to_string(e.first)+"^"+to_string(e.second);o.push_back(s+"]");}}
  sort(o.begin(),o.end());string s;for(auto&x:o)s+=(s.empty()?"":"+")+x;return s;}
ll formula(int n,int m){ll c=conj_(n,m);if(n%2&&n>1){if(2*n<=m&&2*m<=5*n-3)return c-1;if(2*m>=5*n-1&&m<=3*n-2)return c-3;if(m>=3*n-1&&2*m<=7*n-7)return c-2;}return c;}
int main(int c,char**a){int nmax=c-1;vector<int>mx(nmax+2,0);for(int i=1;i<=nmax;i++)mx[i]=atoi(a[i]); // a[i]=max m for rank i
  // slack so that several near-minimisers are seen as well
  ll sl=getenv("SLACK")?atoi(getenv("SLACK")):0;
  vector<vector<ll>>U(nmax+2,vector<ll>(40,-1));
  for(int n=nmax;n>=2;n--)for(int m=max(mx[n],mx[n+1]-1);m>=n;m--){ll u=m<=mx[n]?conj_(n,m)+sl:-1;if(U[n][m+1]>=0)u=max(u,(ll)(U[n][m+1]*(m-2)/(m+1)));if(n<nmax&&U[n+1][m+1]>=0)u=max(u,U[n+1][m+1]);U[n][m]=u;if(m>mx[n])mx[n]=m;}
  vector<Store>prev; vector<map<int,Store>>S(nmax+1);
  for(int n=2;n<=nmax;n++){Mat B;B.m=n;B.n=n;S[n][n].add(B);for(int m=n+1;m<=mx[n];m++){auto t0=chrono::steady_clock::now();Store&o=S[n][m];ll u=U[n][m];
      for(auto&M:S[n][m-1].L)extend(M,u,o);
      if(n>2)for(auto&M:S[n-1][m-1].L)if((ll)M.circ.size()<=u){Mat N=M;N.m=m;N.n=n;o.add(N);}
      ll mn=1e18;for(auto&M:o.L)mn=min(mn,(ll)M.circ.size());int k=0;for(auto&M:o.L)k+=(ll)M.circ.size()==mn;
      if(n==2)continue;
      printf("n=%d m=%d bound U=%lld matroids=%zu min=%lld count=%d conj=%lld formula=%lld %s %.1fs :",n,m,u,o.L.size(),mn,k,conj_(n,m),formula(n,m),o.L.empty()?"EMPTY":mn==formula(n,m)?"OK":"*** DIFFERENT",chrono::duration<double>(chrono::steady_clock::now()-t0).count());
      int pr=0;for(auto&M:o.L)if((ll)M.circ.size()==mn&&pr++<6)printf("  %s",desc(M).c_str());puts("");if(mn<conj_(n,m)){map<string,int>q;for(auto&M:o.L)if((ll)M.circ.size()<=conj_(n,m))q["c="+to_string(M.circ.size())+" "+desc(M)]++;for(auto&e:q)printf("      <=conj: %s x%d\n",e.first.c_str(),e.second);}fflush(stdout);}
    if(n>2)S[n-1].clear();}
  printf("extension leaves %lld\n",nodes);}
