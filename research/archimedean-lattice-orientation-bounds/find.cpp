// Floating power search. Partitions encode least representatives across two full layers.
#include <algorithm>
#include <iostream>
#include <iomanip>
#include <vector>
#include <unordered_map>
#include <cassert>
#include <cmath>
using namespace std;
using Edge=pair<int,int>;
struct Node {double a=0; int age=10000;void add(Node b){a+=b.a;age=min(age,b.age);}};
using Row=unordered_map<string,Node>;
int main(int argc,char **argv){
 int n,m;cin>>n>>m;
 vector<vector<int>> work(n);
 vector<Edge> all;
 int r=2*n;
 while(m--){
 int i,j,d;cin>>i>>j>>d;
 if(j<0)j=r;else j+=d*n;
 if(i>j)swap(i,j);
 work[i].push_back(j);
 all.emplace_back(i,j);
 if(j<n)all.emplace_back(i+n,j+n);
 if(j==r)all.emplace_back(i+n,j);
 }
 string e;
 for(int i=0;i<=r;i++)e+=char(i);
 struct Layer{
  unordered_map<string,int> id;
  vector<string> state;
  vector<int> to,starts{0};
  int intern(const string& z){
   auto [it,fresh]=id.emplace(z,state.size());if(fresh)state.push_back(z);
   return it->second;
  }
 };
 vector<Layer> layer(n);
 layer[0].intern(e);
 vector<Node> a{{1.,0}};
 bool done=false;
 for(int t=1;t<=atoi(argv[1]);++t){
 vector<Node> b=a;
 for(int i=0;i<n;i++){
  Layer& L=layer[i];Layer& R=layer[(i+1)%n];
  if(!done){
  vector<Edge> tests;
  for(auto [u,v]:all)if(u>i)tests.emplace_back(u,v);
  for(int idx=L.starts.size()-1;idx<int(L.state.size());++idx){
   auto dfs=[&](auto &&self,string &s,int k)->void{
    if(k<int(work[i].size())){
     int j=work[i][k];
     if(s[i]==s[j])return;
     string z=s;
     replace(z.begin(),z.end(),max(s[i],s[j]),min(s[i],s[j]));
     self(self,s,k+1);
     self(self,z,k+1);
     return;
    }
    auto it=find(s.begin()+i+1,s.end(),s[i]);if(it==s.end())return;
    for(auto [u,v]:tests)if(s[u]==s[v])return;
    replace(s.begin()+i+1,s.end(),s[i],char(it-s.begin()));s[i]=i;
    if(i==n-1){
      string z=e;
      for(int j=0;j<n;j++)z[j]=s[n+j]-n;
      if(s[r]!=r)z[r]=s[r]-n;
      L.to.push_back(R.intern(z));
    }else L.to.push_back(R.intern(s));
   };
   string u=L.state[idx];dfs(dfs,u,0);
   L.starts.push_back(L.to.size());
  }
  }
  vector<Node> c(R.state.size());
  for(int j=0;j<int(b.size());++j)
   for(int k=L.starts[j];k<L.starts[j+1];k++)c[L.to[k]].add(b[j]);
  c.swap(b);
 }
 double l=1e200,h=0;
 if(!done && b.size()==a.size()){
   done=true;
   for(auto &u:layer){u.id.clear();if(&u!=&layer[0])for(auto &s:u.state)s.clear();}
 }
 a.resize(b.size());
 for(int j=0;j<int(b.size());j++){
   b[j].age=min(b[j].age+1,a[j].age);
   l=min(l,b[j].a/a[j].a);h=max(h,b[j].a/a[j].a);
 }
 if(t%10==0||t==atoi(argv[1]))cerr<<t<<" "<<b.size()<<" "<<setprecision(17)<<l<<" "<<h<<endl;
 double scale=b[0].a;assert(scale>0);
 for(auto &x:b)x.a/=scale;
 a.swap(b);
 }
 for(int j=0;j<int(a.size());j++){
 auto &s=layer[0].state[j];auto x=a[j];
 for(int i=0;i<n;i++)cout<<int(s[i])<<" ";
 cout<<int(s[r])<<" "<<x.age<<" "<<setprecision(17)<<x.a<<"\n";
 }
}
