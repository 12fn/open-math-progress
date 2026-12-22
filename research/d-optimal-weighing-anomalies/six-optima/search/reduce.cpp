// A lossy filter is safe here. Exhaustiveness will be proved separately.
#include <bits/stdc++.h>
using namespace std;
int main(){
 int n;
 set<vector<array<int,4>>> seen;
 while(cin>>n){
  int a[40][3],d[40]={};
  auto put=[&](int i,int j){a[i][d[i]++]=j;};
  put(0,1);put(1,0);
  for(int i=2;i<30;i++){
   put((i-2)/2,i);
   if(i<14)put(i,(i-2)/2);
  }
  for(int i=14;i<n;i++){
   uint64_t x;cin>>x;
   for(int j=0;j<n;j++)if(x>>j&1)put(i,j);
  }
  vector<array<int,4>> key(n);
  for(int i=0;i<n;i++){
   assert(d[i]==3);
   int ways[2][40]={};ways[0][i]=1;
   for(int k=1;k<=11;k++){
    int *p=ways[1-k%2],*q=ways[k%2];
    for(int j=0;j<n;j++)q[j]=p[a[j][0]]+p[a[j][1]]+p[a[j][2]];
    if(k>=8)key[i][k-8]=q[i];
   }
  }
  sort(key.begin(),key.end());
  if(seen.insert(key).second){
   cout<<n;
   for(int i=0;i<n;i++)for(int j:a[i])if(i<j)cout<<" "<<i<<" "<<j;
   cout<<"\n";
  }
 }
}
