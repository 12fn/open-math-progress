#include<bits/stdc++.h>
using namespace std;
int tr(int x){
 int y=0;
 for(int i=0;i<20;i++){
  int j=i/5;
  y|=(x>>i&1)<<((j/2+j%2*2)*5+(5-i%5)%5);
 }
 return y;
}
using V=vector<int>;
int cnt[8],best=0;
bool orth(int a,int b){return __builtin_popcount(a^b)==10;}
V filt(const V &v,int x){
 V u;
 for(int y:v)if(orth(x,y))u.push_back(y);
 return u;
}
void expand(V &a,V v){
 if(a.size()>best){
  best=a.size();cerr<<best<<": ";for(int i:a)cerr<<i<<" ";cerr<<endl;
 }
 while(a.size()+v.size()>best){
  int x=v.back();v.pop_back();
  a.push_back(x);expand(a,filt(v,x));a.pop_back();
 }
}
void gen(V &a,V v,V other,int goal){
 cnt[a.size()/2]++;
 if(a.size()/2==goal){
  expand(a,other);
  return;
 }
 while(v.size()+a.size()/2>=goal){
  int x=v.back();v.pop_back();
  int y=tr(x);
  a.push_back(x);a.push_back(y);
  gen(a,filt(filt(v,x),y),filt(filt(other,x),y),goal);
  a.pop_back();a.pop_back();
 }
}
int main(int argc,char **argv){
 V v,other,a;
 for(int i=0;i<(1<<20);i++){
  int t=__builtin_popcount(i&31);
  if(t>2||__builtin_popcount(i>>5&31)!=t||__builtin_popcount(i>>10&31)!=t||__builtin_popcount(i>>15)!=t)continue;
  if(i<tr(i)&&orth(i,tr(i)))v.push_back(i);
  other.push_back(i);
 }
 cerr<<v.size()<<" "<<other.size()<<endl;
 gen(a,v,other,atoi(argv[1]));
 for(int i:cnt)cerr<<i<<" ";cerr<<endl;
}
