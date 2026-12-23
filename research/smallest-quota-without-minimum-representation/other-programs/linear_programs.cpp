// Method 2: one exact linear program per weight. Not needed for check.sh.
// Lists all multisets of the weights 1..q-1 with at most ceil(q/w) copies of the weight w, quota q (Lemma 5 in PROOF.md).
// Keeps the vectors in which no weight can be lowered by 1 (Lemma 6). For each weight it proves x_i >= w_i for every integer
// representation x by an exact dual linear program (fraction-free simplex in integers, overflow checked).
// CAND = vector for which no minimum representation was found.
// g++ -O3 -o linear_programs linear_programs.cpp ; ./linear_programs q ; ./linear_programs q part 27 (parts 0 to 26)
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
#include <ctime>
using namespace std; typedef long long ll; typedef __int128 LL;
int q; int cap[64]; vector<int> W,M; // types
ll cntAll=0,cntLoc=0,cntLP=0,cntBad=0,cntNonInt=0; int part=0,parts=1; int minN=99; ll cntRed=0;
static ll chk(LL v){ if(v>(LL)4e18||v<-(LL)4e18){puts("OVERFLOW");exit(1);} return (ll)v;}
// max sum b_j y_j, A y <= c, y>=0 ; r rows. returns true once value > target ; val as num/den at the end
bool lp(const vector<vector<ll>>&cols,const vector<ll>&b,const vector<ll>&c,ll target,ll&num,ll&den){
  int r=c.size(),n=cols.size(),N=n+r; vector<vector<ll>> T(r+1,vector<ll>(N+1,0));
  for(int i=0;i<r;i++){for(int j=0;j<n;j++)T[i][j]=cols[j][i];T[i][n+i]=1;T[i][N]=c[i];}
  for(int j=0;j<n;j++)T[r][j]=-b[j];
  vector<int> B(r);for(int i=0;i<r;i++)B[i]=n+i; ll d=1,big=64; int it=0;
  while(true){
    if(T[r][N]>target*d){num=T[r][N];den=d;return true;}
    int e=-1; if(it<40){ll best=0;for(int j=0;j<N;j++)if(T[r][j]<best){best=T[r][j];e=j;}}
    else for(int j=0;j<N;j++)if(T[r][j]<0){e=j;break;}
    if(e<0){num=T[r][N];den=d;return false;}
    int l=-1;for(int i=0;i<r;i++)if(T[i][e]>0){ if(l<0){l=i;continue;}
      LL x=(LL)T[i][N]*T[l][e],y=(LL)T[l][N]*T[i][e]; if(x<y||(x==y&&B[i]<B[l]))l=i;}
    if(l<0){puts("UNBOUNDED");exit(1);}
    ll p=T[l][e];
    if(big<(1LL<<30)){ // products below 2^61: plain 64-bit arithmetic is exact
      ll nb=0; const ll*L=T[l].data(); for(int i=0;i<=r;i++)if(i!=l){ll*R=T[i].data();ll f=R[e]; if(!f&&p==d)continue;
        if(d==1)for(int j=0;j<=N;j++)R[j]=R[j]*p-f*L[j]; else for(int j=0;j<=N;j++){ll v=R[j]*p-f*L[j];R[j]=v?v/d:0;}
        for(int j=0;j<=N;j++){ll v=R[j]<0?-R[j]:R[j];if(v>nb)nb=v;}} if(nb>big)big=nb; }
    else for(int i=0;i<=r;i++)if(i!=l){ll f=T[i][e];for(int j=0;j<=N;j++){LL v=(LL)T[i][j]*p-(LL)f*T[l][j];T[i][j]=chk(v/d);}}
    d=p;B[l]=e;it++;
  }
}
int nmaxA=99;
void handle(){ if(nmaxA<99){int z=0;for(int m:M)z+=m; if(z>nmaxA)return;}
  cntAll++; int t=W.size(); if(!t)return; int tot=0;for(int i=0;i<t;i++)tot+=W[i]*M[i]; if(tot<q)return;
  // subset sums with bitmasks: cont(i): coalition with weight q containing i ; out(i): weight q-1 missing one i
  for(int i=0;i<t;i++){ unsigned long long A=1; 
    for(int j=0;j<t;j++)for(int k=0;k<M[j]-(j==i);k++)A|=A<<W[j]; 
    if(!((A>>(q-W[i]))&1))return; if(!((A>>(q-1))&1))return; }
  cntLoc++;
  vector<vector<int>> Win,Los; vector<int> k(t,0); int s=0;
  while(true){ 
    if(s>=q){bool ok=true;for(int i=0;i<t&&ok;i++)if(k[i]&&s-W[i]>=q)ok=false;if(ok)Win.push_back(k);}
    else {bool ok=true;for(int i=0;i<t&&ok;i++)if(k[i]<M[i]&&s+W[i]<q)ok=false;if(ok)Los.push_back(k);}
    int i=0;while(i<t){ if(k[i]<M[i]&&s<q){k[i]++;s+=W[i];break;} s-=k[i]*W[i];k[i]=0;i++;} if(i==t)break; }
  bool bad=false; string msg; vector<int> U=W;
  for(int i=0;i<t;i++){ // variables: x (single player of type i), y_j (average of the others), Q ; 
    vector<vector<ll>> cols;vector<ll> b; bool rest=M[i]>1; int r=t+2;
    auto add=[&](const vector<int>&k,bool win){ for(int in=0;in<2;in++){ if(in&&!k[i])continue; if(!in&&k[i]==M[i])continue;
        vector<ll> c(r,0); int sg=win?1:-1; for(int j=0;j<t;j++)c[j]=sg*(k[j]-(j==i?in:0)); 
        // average over the others: count of others in the coalition times average weight
        c[t]=sg*in; c[t+1]=-sg; cols.push_back(c); b.push_back(win?0:1);} };
    for(auto&k:Win)add(k,true); for(auto&k:Los)add(k,false);
    vector<ll> c(r,0);c[t]=1; ll nu,de; cntLP++;
    if(!lp(cols,b,c,W[i]-1,nu,de)){bad=true;U[i]=(int)((nu+de-1)/de);char z[80];sprintf(z," w=%d LP=%lld/%lld",W[i],nu,de);msg+=z;}
    (void)rest;
  }
  if(bad){ // U = rounded-up LP bounds. If U represents the same game, U is the minimum representation.
    int mn=1<<30,mx=0;
    for(auto&k:Win){int z=0;for(int i=0;i<t;i++)z+=k[i]*U[i];if(z<mn)mn=z;}
    for(auto&k:Los){int z=0;for(int i=0;i<t;i++)z+=k[i]*U[i];if(z>mx)mx=z;}
    if(mn>mx){cntRed++;return;}
    cntBad++;int n=0;for(int m:M)n+=m; printf("CAND q=%d n=%d [",q,n);for(int i=t-1;i>=0;i--)for(int c=0;c<M[i];c++)printf("%d ",W[i]);printf("]%s\n",msg.c_str());}
}
void rec(int w){ if(w==0){handle();return;}
  for(int m=0;m<=cap[w];m++){ if(m){W.push_back(w);M.push_back(m);} rec(w-1); if(m){W.pop_back();M.pop_back();}}}
int main(int a,char**v){ q=atoi(v[1]); if(getenv("NMAX"))nmaxA=atoi(getenv("NMAX")); if(a>3){part=atoi(v[2]);parts=atoi(v[3]);}
  for(int w=1;w<q;w++)cap[w]=(q+w-1)/w;
  if(parts==1)rec(q-1); else { // split on multiplicities of q-1,q-2,q-3 (27 parts)
    int x=part; int w=q-1; for(int i=0;i<3;i++,w--){int m=x%3;x/=3;if(m){W.push_back(w);M.push_back(m);}} rec(w);}
  printf("q=%d part %d/%d vectors=%lld locally_minimal=%lld LPs=%lld reduced=%lld candidates=%lld time=%.1f\n",q,part,parts,cntAll,cntLoc,cntLP,cntRed,cntBad,(double)clock()/CLOCKS_PER_SEC);}
