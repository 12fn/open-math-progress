// Optimise the weighted signature inequality, with a separator for sorted profiles.
#include <bits/stdc++.h>
using namespace std;
int k,q,n,u;
using Z=long long;
struct entry{double v;int index;};
vector<double> w;
vector<int> f;
vector<vector<int>> orders;
vector<vector<double>> lens;
vector<int> xmin;
double dp(){
 const double INF=1e30; vector<entry> a((n+1)*(u+1),{INF,-1}),b(a);
 auto ix=[](int s,int x){return s*(u+1)+x;};
 vector<vector<short>> v(k,vector<short>(a.size()));
 a[ix(0,u)]={0,u};
 for(int i=0;i<k;i++){
  int l=k-1-i;
  vector<double> vals(u+1);
  for(int x=0;x<=u;x++) vals[x]=w[i]*(w[i]>=0?f[x]:min(n,x*(q+1)))-lens[l][x];
  fill(b.begin(),b.end(),entry{INF,-1});
  for(int s=0;s<=min(i*u,n);s++){
   entry best={INF,-1};
   for(int x=u;x>=0;x--){
    auto d=a[ix(s,x)];
    if(d.v<best.v)best=d;
    if(s+x>n||s+x*(k-i)<n||best.index<0)continue;
    b[ix(s+x,x)]={best.v+vals[x],x};
    v[i][ix(s+x,x)]=best.index;
   }
  }
  swap(a,b);
 }
 entry r={INF,-1};for(int x=0;x<=u;x++)if(a[ix(n,x)].v<r.v)r=a[ix(n,x)];
 int x=r.index,s=n;
 xmin.resize(k);for(int i=k-1;i>=0;i--){
  xmin[i]=x;int y=v[i][ix(s,x)];s-=x;x=y;
 }
 return r.v;
}
int main(int argc,char**argv){
 q=atoi(argv[1]);k=atoi(argv[2]);int loops=atoi(argv[3]);
 n=q*q+q+1;u=1<<(k-2); if(n>k*u)return 0;
 orders.resize(k);lens.resize(k);
 f.resize(u+1);
 for(int b=0;b<=u;b++)for(int j=1;j<=q+1;j++)f[b]=max(f[b],(2*j*b*(q+1)-b*(b-1)+j*(j+1)-1)/(j*(j+1)));
 w.resize(k);
 double high=-1e30;vector<double> sol;
 for(int t=0;t<loops;t++){
  if(t<k)for(int i=0;i<k;i++)w[i]=(i<=t);
  if(t==k)w=sol;
  vector<double> c(1<<k);
  for(int i=1;i<int(c.size());i++)c[i]=c[i&(i-1)]+w[__builtin_ctz(i)];
  for(int i=0;i<k;i++){
   auto &a=orders[i];a.clear();for(int z=0;z<(1<<k);z++)if(!(z>>i&1))a.push_back(z);
   sort(a.begin(),a.end(),[&](int x,int y){return c[x]>c[y];});
   lens[i].resize(u+1);for(int j=0;j<u;j++)lens[i][j+1]=lens[i][j]+c[a[j]];
  }
  double z=dp();
  if(z>high){sol=w;high=z;}
  if(z>0.0001){cerr<<q<<" "<<k<<" PASS "<<z<<" ";for(auto x:w)cerr<<x<<" ";cerr<<endl;return 0;}
  if(t<k)continue;
  vector<double> g(k);for(int i=0;i<k;i++)g[i]=w[i]>=0?f[xmin[i]]:min(n,xmin[i]*(q+1));
  for(int j=0;j<k;j++)for(int l=0;l<xmin[k-1-j];l++)for(int i=0;i<k;i++)g[i]-=orders[j][l]>>i&1;
  for(int i=0;i<k;i++)w[i]+=g[i]*.4/n/sqrt(1+.1*t);
  sort(w.rbegin(),w.rend());
  for(int i=k-1;i>=0;i--)w[i]/=w[0];
 }
 cerr<<q<<" "<<k<<" fail "<<high<<" ";for(auto x:sol)cerr<<x<<" ";cerr<<endl;
}
