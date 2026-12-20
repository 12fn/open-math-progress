// Discovery only. Minimize excess standard cubics using quadratic forms,
// then perturb individual weights. Ties go to the first index pair.
#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#include <random>
#include <cmath>
using namespace std;
using ll=long long;
using W=array<ll,36>;
using P=pair<int,int>;
mt19937 rng;
int n,nt, best=10000;
vector<int> vals;
vector<vector<P>> fib;
void setup(int bal) {
 set<int>s;
 for(int b=0;b<128;b++){
  int p[]={0,0,1,1,bal?2:3,bal?2:3};
  int a[4]={};
  for(int i=0;i<6;i++) a[2*((b>>p[i])&1)+((b>>(i+1))&1)]++;
  s.insert((a[0]+a[1])/2*1024 + a[0]*32+a[2]);
 }
 vals.assign(s.begin(),s.end());
 n=vals.size();
 map<int,vector<P>> d;
 set<int> t;
 for(int i=0;i<n;i++)for(int j=i;j<n;j++){
  d[vals[i]+vals[j]].push_back({i,j});
  for(int k=j;k<n;k++) t.insert(vals[i]+vals[j]+vals[k]);
 }
 nt=t.size();
 for(auto &e:d) fib.push_back(e.second);
 cerr<<n<<" "<<fib.size()<<" "<<nt<<endl;
}
int score(const W&w){
 unsigned long long g[36]={};
 for(auto &f:fib){
  auto [i,j]=f[0]; ll z=w[i]+w[j];
  for(auto [a,b]:f) if(w[a]+w[b]<z) i=a,j=b,z=w[a]+w[b];
  g[i]|=1ull<<j;
 }
 int t=0;
 for(int i=0;i<n;i++)for(auto u=g[i];u;u&=u-1){
  int j=__builtin_ctzll(u);
  t+=__builtin_popcountll(g[i]&g[j]);
 }
 if(t-nt<best) {
  best=t-nt;
  cout<<best<<":";
  for(int i=0;i<n;i++)cout<<" "<<w[i];
  cout<<endl;
 }
 return t-nt;
}
int main(int argc,char**argv){
 setup(atoi(argv[1])); rng.seed(atoi(argv[2]));
 for(int run=0;best && run<5000;run++){
  W w={};
  int h[6];for(int &x:h)x=int(rng()%21)-10;
  if(run%3==0)h[0]=100;
  for(int i=0;i<n;i++){
   int k=vals[i]/1024,a=vals[i]/32%32,c=vals[i]%32;
   w[i]=10000ll*(h[0]*k*k+h[1]*a*a+h[2]*c*c+h[3]*a*c+h[4]*k*a+h[5]*k*c)+int(rng()%4000);
  }
  int t=score(w);
  for(int it=0;it<8000&&best;it++){
   W u=w;
   int x=rng()%n;
   int scale=(1<<(rng()%20));
   u[x]+=int(rng()%(2*scale+1))-scale;
   int s=score(u);
   if(s<=t||uniform_real_distribution<>()(rng)<exp((t-s)/(2.5*(8000-it)/8000)))w=u,t=s;
  }
 }
}
