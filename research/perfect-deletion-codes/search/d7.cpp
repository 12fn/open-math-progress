#include <bits/stdc++.h>
using namespace std;
using U=unsigned long long;
using W=array<int,5>;
map<U,W> seen;
vector<pair<U,W>> opt[35]; W w;
void gen(int i,U m){
 if(i==5){if(w[1]==1||!seen.count(m))seen[m]=w;return;}
 for(int a=1;a<35;a++){
 U t=m;for(int j=0;j<i;j++){
 int b=(a+35-w[j])%35;
 if(b%7==0 || (t>>b&1))goto fail;
 t|=1ULL<<b;
 }
 w[i]=a;gen(i+1,t);
 fail:;
 }
}
vector<W> ans;
bool dfs(U m){
 if(!m){for(auto w:ans){for(int x:w)cout<<x<<" ";cout<<endl;}return true;}
 if(ans.size()==2){if(seen.count(m)){ans.push_back(seen[m]);return dfs(0);}return false;}
 for(auto &[a,b]:opt[__builtin_ctzll(m)])if((a&m)==a){ans.push_back(b);if(dfs(m^a))return true;ans.pop_back();}
 return false;
}
int main(){gen(1,0);cerr<<seen.size()<<endl;U m=0;
for(auto &[a,b]:seen){m|=a;for(int i=0;i<35;i++)if(a>>i&1)opt[i].push_back({a,b});}
for(auto &[a,b]:seen)if(b[1]==1){ans.push_back(b);if(dfs(m^a))return 0;ans.pop_back();}
}
