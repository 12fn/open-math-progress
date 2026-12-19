// Own implementation of the proof.md section 6 weighted test (min D over decreasing z, sum n, z_i<=2^(k-2)).
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
ll fq(ll q, ll x){ if(!x) return 0; ll best=0; for(ll j=1;j<=q+1;j++){ ll num=2*j*(q+1)*x-x*(x-1), den=j*(j+1); ll c = num>=0 ? (num+den-1)/den : -((-num)/den); best=max(best,c);} return best; }
int main(int argc,char**argv){ ll q,k; vector<ll> w; 
  string line; while(getline(cin,line)){ istringstream is(line); if(!(is>>q>>k)) continue; w.assign(k,0); for(auto&x:w) is>>x;
    ll n=q*q+q+1, cap=1LL<<(k-2); vector<ll> f(cap+1); for(ll x=0;x<=cap;x++) f[x]=fq(q,x);
    vector<vector<ll>> U(k); // U[i][b]: sum of b largest subset weights of [k]\{i}
    for(int i=0;i<k;i++){ vector<ll> ws; vector<int> idx; for(int j=0;j<k;j++) if(j!=i) idx.push_back(j);
      for(int m=0;m<(1<<(k-1));m++){ ll s=0; for(int b=0;b<k-1;b++) if(m>>b&1) s+=w[idx[b]]; ws.push_back(s);} sort(ws.rbegin(),ws.rend());
      U[i].assign(cap+1,0); for(ll b=1;b<=cap;b++) U[i][b]=U[i][b-1]+ws[b-1]; }
    const ll INF=LLONG_MAX/4; // process positions from last (i=k) backwards: z_k smallest
    // B[b][s]: min cost of positions i..k with all z<=b, sum s
    vector<ll> B((cap+1)*(n+1),INF), NB((cap+1)*(n+1));
    for(ll b=0;b<=cap;b++) B[b*(n+1)+0]=0; // empty suffix
    for(int i=k-1;i>=0;i--){ // 0-indexed position i uses weight w[i] and U index k-1-i
      for(ll b=0;b<=cap;b++) for(ll s=0;s<=n;s++){ ll best = b? NB[(b-1)*(n+1)+s] : INF;
          if(s>=b && B[b*(n+1)+s-b]<INF){ ll c=B[b*(n+1)+s-b]+w[i]*f[b]-U[k-1-i][b]; if(c<best) best=c; }
          if(b==0 && s==0 && B[0]<INF){ ll c=B[0]+w[i]*f[0]-U[k-1-i][0]; best=min(best,c);} 
          NB[b*(n+1)+s]=best; }
      swap(B,NB); }
    ll m=B[cap*(n+1)+n]; printf("q=%lld k=%lld minD=%lld %s\n",q,k,m, m>0?"EXCLUDED":"not excluded"); fflush(stdout);} }
