#include <bits/stdc++.h>
using namespace std;
using V=vector<int>;
mt19937 rng(123);
int best;
V all;
bool comp(int a,int b){return __builtin_popcount(a^b)==12;}
void rec(V x,V v){
 if((int)x.size()>best){
  best=x.size();
  cerr<<x.size()<<" "<<v.size()<<"\n";
  for(int i:x)cerr<<i<<" ";cerr<<endl;
  if(best>=14)exit(0);
 }
 while(x.size()+v.size()>best){
   int i=v.back();v.pop_back();
   V w;
   for(int j:v)if(comp(i,j))w.push_back(j);
   x.push_back(i);rec(x,w);x.pop_back();
 }
}
int main(){
 for(int i=1;i<1024;i+=2)if(__builtin_popcount(i)==5)for(int j=0;j<16384;j++)if(__builtin_popcount(j)==7)all.push_back(i+1024*j);
 for(int t=0;t<10000;t++){
   V x,v=all;
   for(int k=0;k<6;k++){
    int i=v[rng()%v.size()];
    x.push_back(i);
    V w;
    for(int j:v)if(comp(i,j))w.push_back(j);
    v.swap(w);
   }
   shuffle(v.begin(),v.end(),rng);
   rec(x,v);
 }
}
