// circulant determinant fibres over explicit chain rings; tables, subset-DP determinant (no division, no group-algebra shortcut)
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef vector<int> P;
struct Ring{string name;int q,p,N;vector<vector<int>>A,M;vector<int>neg;int one;};
// coefficients c_i mod md[i], relation x^d = -f (f low coeffs) ; 2 variables via flattening: base Z[y]/(g) then x^d=...
// element = coefficient array [i][j] (x^i y^j), modulus md[i] ; y^r = sum gy[j] y^j ; x^d = sum over ex[i][j]
Ring mk(string name,int p,int r,vector<int>gy,int d,vector<vector<int>>ex,vector<int>md){
  Ring R;R.name=name;R.p=p;int L=d*r;vector<int>m(L);for(int i=0;i<d;i++)for(int j=0;j<r;j++)m[i*r+j]=md[i];
  int N=1;for(int x:m)N*=x;R.N=N;R.q=1;for(int i=0;i<r;i++)R.q*=p;
  auto dec=[&](int v){P c(L);for(int i=0;i<L;i++){c[i]=v%m[i];v/=m[i];}return c;};
  auto enc=[&](vector<ll>c){int v=0;for(int i=L-1;i>=0;i--){ll z=((c[i]%m[i])+m[i])%m[i];v=v*m[i]+z;}return v;};
  auto ymul=[&](vector<ll>a,vector<ll>b){vector<ll>t(2*r-1);for(int i=0;i<r;i++)for(int j=0;j<r;j++)t[i+j]+=a[i]*b[j];for(int i=2*r-2;i>=r;i--){for(int j=0;j<r;j++)t[i-r+j]+=t[i]*gy[j];t[i]=0;}t.resize(r);return t;};
  R.A.assign(N,vector<int>(N));R.M=R.A;R.neg.resize(N);vector<P>D(N);for(int i=0;i<N;i++)D[i]=dec(i);
  for(int a=0;a<N;a++)for(int b=0;b<N;b++){vector<ll>s(L);for(int i=0;i<L;i++)s[i]=D[a][i]+D[b][i];R.A[a][b]=enc(s);
    vector<vector<ll>>t(2*d-1,vector<ll>(r));
    for(int i=0;i<d;i++)for(int j=0;j<d;j++){vector<ll>u(D[a].begin()+i*r,D[a].begin()+i*r+r),v(D[b].begin()+j*r,D[b].begin()+j*r+r);auto w=ymul(u,v);for(int k=0;k<r;k++)t[i+j][k]+=w[k];}
    for(int i=2*d-2;i>=d;i--)for(int j=0;j<d;j++){vector<ll>e(ex[j].begin(),ex[j].end());auto w=ymul(t[i],e);for(int k=0;k<r;k++)t[i-d+j][k]+=w[k];}
    vector<ll>o(L);for(int i=0;i<d;i++)for(int k=0;k<r;k++)o[i*r+k]=t[i][k];R.M[a][b]=enc(o);}
  for(int a=0;a<N;a++)for(int b=0;b<N;b++)if(!R.A[a][b])R.neg[a]=b;
  R.one=1;return R;}
bool valid(Ring&R){mt19937 g(1);ll T=(ll)R.N*R.N*R.N;bool all=T<=20000000;ll K=all?T:3000000;for(ll z=0;z<K;z++){int a,b,c;if(all){a=z%R.N;b=z/R.N%R.N;c=z/R.N/R.N;}else{a=g()%R.N;b=g()%R.N;c=g()%R.N;}
  if(R.M[R.M[a][b]][c]!=R.M[a][R.M[b][c]]||R.M[a][R.A[b][c]]!=R.A[R.M[a][b]][R.M[a][c]]||R.M[a][b]!=R.M[b][a])return false;}return true;}
int fails=0;
void run(Ring&R,vector<int>ns){int N=R.N;vector<int>unit(N);vector<int>U;for(int a=0;a<N;a++){for(int b=0;b<N;b++)if(R.M[a][b]==R.one)unit[a]=1;if(unit[a])U.push_back(a);}
  int nonu=N-U.size();if(N/nonu!=R.q||N%nonu){printf("%s NOT LOCAL as expected\n",R.name.c_str());fails++;return;}
  int g=-1;for(int a=0;a<N&&g<0;a++)if(!unit[a]){set<int>I;for(int b=0;b<N;b++)I.insert(R.M[a][b]);if((int)I.size()==nonu)g=a;}
  if(g<0){printf("%s not chain\n",R.name.c_str());fails++;return;}
  vector<int>pw{R.one};while(pw.back()!=0)pw.push_back(R.M[pw.back()][g]);if(nonu==1){pw={R.one,0};}int e=pw.size()-1;
  int P=0;for(int i=0;i<R.p;i++)P=R.A[P][R.one];set<int>I;for(int b=0;b<N;b++)I.insert(R.M[P][b]);bool unram=(int)I.size()==nonu;
  set<int>v1;for(int u:U)v1.insert(R.M[u][pw[min(1,e)]]);
  for(int n:ns){ll T=1;for(int i=0;i<n;i++)T*=N;vector<ll>c(N);vector<int>a(n);vector<int>dp(1<<n);
   for(ll z=0;z<T;z++){ll y=z;for(int i=0;i<n;i++){a[i]=y%N;y/=N;}
     dp[0]=R.one;for(int S=1;S<(1<<n);S++){int row=__builtin_popcount(S)-1,s=0;for(int j=0;j<n;j++)if(S>>j&1){int t=R.M[dp[S^(1<<j)]][a[(j-row+n)%n]];if(__builtin_popcount(S>>(j+1))&1)t=R.neg[t];s=R.A[s][t];}dp[S]=s;}
     c[dp[(1<<n)-1]]++;}
   bool c53=true,c52=true,nonunit52=true,all=true;for(int u:U)c53&=c[u]>0;for(int s=0;s<=e;s++)for(int u:U)if(c[pw[s]]!=c[R.M[u][pw[s]]]){c52=false;if(s)nonunit52=false;}
   for(int x=0;x<N;x++)all&=c[x]>0;bool val1=false;for(int x:v1)val1|=c[x]>0;
   bool pred=(n%R.p)||unram;bool ok=(c52==pred)&&(c53==pred);
   bool predall=(n%R.p)||e==1; ok&=all==predall; if(n%R.p==0&&e>1)ok&=!val1;
   ll su=0;for(int u:U)su+=c[u];
   int hit=0;for(int u:U)hit+=c[u]>0;
   printf("%-26s |R|=%d q=%d e=%d m=pR:%d n=%d  5.2=%d 5.3=%d pred=%d units hit %d/%zu nonunit5.2=%d all=%d unitfibre=%lld/%zu %s\n",R.name.c_str(),N,R.q,e,unram,n,c52,c53,pred,hit,U.size(),nonunit52,all,su,U.size(),ok?"ok":"*** MISMATCH");if(!ok)fails++;fflush(stdout);}
}
int main(){
 auto go=[&](Ring R,vector<int>ns){if(!valid(R)){printf("%s INVALID\n",R.name.c_str());fails++;return;}run(R,ns);};
 auto Z=[&](int p,int m,string s){return mk(s,p,1,{0},1,{{0}},{m});};
 go(Z(2,16,"Z/16"),{2,3,4});go(Z(2,32,"Z/32"),{2});go(Z(2,64,"Z/64"),{2});go(Z(2,8,"Z/8"),{4,6});go(Z(2,4,"Z/4"),{6,8});go(Z(3,27,"Z/27"),{3});go(Z(3,9,"Z/9"),{6});go(Z(3,81,"Z/81"),{3});go(Z(5,25,"Z/25"),{5});
 // Galois rings: y^2=-y-1 ; y^3 = -y-1 (x^3+x+1) ; GR(9,2): y^2=-1
 go(mk("GR(4,2)",2,2,{-1,-1},1,{{0,0}},{4}),{2,4});go(mk("GR(8,2)",2,2,{-1,-1},1,{{0,0}},{8}),{2,3});go(mk("GR(16,2)",2,2,{-1,-1},1,{{0,0}},{16}),{2});
 go(mk("GR(4,3)",2,3,{-1,-1,0},1,{{0,0,0}},{4}),{2});go(mk("GR(8,3)",2,3,{-1,-1,0},1,{{0,0,0}},{8}),{2});go(mk("GR(9,2)",3,2,{-1,0},1,{{0,0}},{9}),{3});
 // ramified, char p^k
 go(mk("Z8[x]/(x^2-2)",2,1,{0},2,{{2},{0}},{8,8}),{2,3});go(mk("Z4[x]/(x^2+2x+2)",2,1,{0},2,{{-2},{-2}},{4,4}),{2,4});go(mk("Z4[x]/(x^2-2,2x)",2,1,{0},2,{{2},{0}},{4,2}),{2,3,4,6});
 go(mk("Z4[x]/(x^3-2,2x)",2,1,{0},3,{{2},{0},{0}},{4,2,2}),{2,4});
 go(mk("Z9[x]/(x^2-3)",3,1,{0},2,{{3},{0}},{9,9}),{3,2});go(mk("Z9[x]/(x^2-6,3x)",3,1,{0},2,{{6},{0}},{9,3}),{3});
 go(mk("GR(4,2)[x]/(x^2-2,2x)",2,2,{-1,-1},2,{{2,0},{0,0}},{4,2}),{2});
 // char p
 go(mk("F2[t]/t^3",2,1,{0},3,{{0},{0},{0}},{2,2,2}),{2,4,6});go(mk("F2[t]/t^4",2,1,{0},4,{{0},{0},{0},{0}},{2,2,2,2}),{2});go(mk("F4[t]/t^2",2,2,{-1,-1},2,{{0,0},{0,0}},{2,2}),{2,3,4});go(mk("F8[t]/t^2",2,3,{-1,-1,0},2,{{0,0,0},{0,0,0}},{2,2}),{2});
 go(mk("F3[t]/t^2",3,1,{0},2,{{0},{0}},{3,3}),{3,6});go(mk("F5[t]/t^2",5,1,{0},2,{{0},{0}},{5,5}),{5});go(mk("F2[t]/t^2",2,1,{0},2,{{0},{0}},{2,2}),{2,6,8});
 // fields
 go(mk("F4",2,2,{-1,-1},1,{{0,0}},{2}),{2,4,6});go(mk("F8",2,3,{-1,-1,0},1,{{0,0,0}},{2}),{2,4});go(mk("F9",3,2,{-1,0},1,{{0,0}},{3}),{3,6});
 printf("fails %d\n",fails);}
