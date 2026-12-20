// Independent exhaustive search for seeds of the ZFM structure:
//   c=(a,b), d=(a,-b), |a|=n-1, |b|=n+1, M=2n, (c,d) an (M, n-1)-CZCP (Definition 3).
// Reduction (derived independently in AUDIT.md): conditions <=> C_a(k)+C_b(k)=0, k=1..n-1.
// Search: lags processed from k=n-1 downward; at lag k all needed entries (outer n-k-1 of a,
// outer n-k+1 of b from each end) are assigned, then the lag sum is checked exactly.
// Normalization only: a0=+1, b0=+1 (independent negation), b1=+1 (alternation x_i->(-1)^i x_i).
// No mirror/reversal-product lemmas are used. Every survivor is re-verified against Definition 3
// directly on (c,d).
#include <bits/stdc++.h>
using namespace std;
int n; int A[200], Bv[200]; bool asA[200], asB[200];
vector<vector<pair<int,int>>> newv; // per step: list of (which,index) which=0 a,1 b
long long nodes=0, sols=0; int split_depth=-1, part=-1, nparts=1; long long splitctr=0;
vector<string> found;
int rho(const vector<int>&x,const vector<int>&y,int u){ int N=x.size(); long s=0;
  if(u>=0){ for(int i=0;i+u<N;i++) s+=x[i]*y[i+u]; } else { for(int i=0;i-u<N;i++) s+=x[i-u]*y[i]; } return s; }
bool defcheck(){ // Definition 3 on c,d of length N=2n with Z=n-1
  int N=2*n, Z=n-1; vector<int> c,d;
  for(int i=0;i<n-1;i++){c.push_back(A[i]);d.push_back(A[i]);}
  for(int i=0;i<=n;i++){c.push_back(Bv[i]);d.push_back(-Bv[i]);}
  for(int u=-(N-1);u<=N-1;u++){ int au=abs(u); if(au==0) continue;
    bool T1=au<=Z, T2=au>=N-Z && au<=N-1;
    if((T1||T2) && rho(c,c,u)+rho(d,d,u)!=0) return false;
    if(T2 && rho(c,d,u)+rho(d,c,u)!=0) return false; }
  return true; }
int lagsum(int k){ int s=0; for(int i=0;i+k<=n-2;i++) s+=A[i]*A[i+k]; for(int i=0;i+k<=n;i++) s+=Bv[i]*Bv[i+k]; return s; }
void rec(int step,int vi){
  if(step==(int)newv.size()){ // all lags done, everything assigned?
    for(int i=0;i<n-1;i++) assert(asA[i]); for(int i=0;i<=n;i++) assert(asB[i]);
    if(!defcheck()){ fprintf(stderr,"BUG: survivor fails Definition 3\n"); exit(2);} 
    sols++; string s; for(int i=0;i<n-1;i++) s+=A[i]>0?'+':'-'; s+=' '; for(int i=0;i<=n;i++) s+=Bv[i]>0?'+':'-'; found.push_back(s); return; }
  if(vi==(int)newv[step].size()){
    nodes++;
    int k=n-1-step;
    if(lagsum(k)!=0) return;
    if(step==split_depth){ if((splitctr++)%nparts!=part) return; }
    rec(step+1,0); return; }
  auto [w,i]=newv[step][vi];
  int *X = w? Bv:A; bool *as = w? asB:asA;
  int lo=-1,hi=1;
  if((w==0&&i==0)||(w==1&&(i==0||i==1))){ lo=1; }
  as[i]=true;
  for(int v=lo; v<=hi; v+=2){ X[i]=v; rec(step,vi+1); }
  as[i]=false;
}
int main(int argc,char**argv){ n=atoi(argv[1])/2; if(argc>2){split_depth=atoi(argv[2]);part=atoi(argv[3]);nparts=atoi(argv[4]);}
  // build schedule: step s handles lag k=n-1-s, s=0..n-2
  vector<char> sa(n-1,0), sb(n+1,0);
  for(int s=0;s<=n-2;s++){ int k=n-1-s; vector<pair<int,int>> v;
    for(int i=0;i+k<=n-2;i++){ for(int j:{i,i+k}) if(!sa[j]){sa[j]=1;v.push_back({0,j});} }
    for(int i=0;i+k<=n;i++){ for(int j:{i,i+k}) if(!sb[j]){sb[j]=1;v.push_back({1,j});} }
    newv.push_back(v); }
  // any entry never used by any lag? (only possible for tiny n) -> append to last step freely
  for(int j=0;j<n-1;j++) if(!sa[j]) newv.back().push_back({0,j});
  for(int j=0;j<=n;j++) if(!sb[j]) newv.back().push_back({1,j});
  rec(0,0);
  printf("M=%d solutions=%lld nodes=%lld\n",2*n,sols,nodes);
  for(auto&s:found) printf("  %s\n",s.c_str());
}
