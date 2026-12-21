#include <bits/stdc++.h>
using namespace std;
using Mask=uint32_t;
Mask g[28],avail;
constexpr Mask bit(int i){return 1u<<i;}
constexpr Mask all=bit(28)-1;
void put(int x,int y){
 g[x]|=bit(y);g[y]|=bit(x);
 if(__builtin_popcount(g[x])==3)avail&=~bit(x);
 if(__builtin_popcount(g[y])==3)avail&=~bit(y);
}
Mask allow(int x){
 Mask seen=0, layer=bit(x);
 for(int j=0;j<5;j++){
  Mask s=0;
  for(auto l=layer;l;l&=l-1)s|=g[__builtin_ctz(l)];
  seen|=layer;
  layer=s&~seen;
 }
 return avail&~(seen|layer);
}
long long nodes,graphs;
using Color=array<unsigned long long,28>;
map<Color,vector<array<Mask,28>>> groups;
int types;
Color refine(const Mask *a){
 Color z{},tmp;
 z.fill(1);
 for(int i=0;i<28;i++){
  int s[28]={};s[i]=1;
  for(int j=0;j<9;j++){
   int u[28]={};
   for(int x=0;x<28;x++)for(auto t=a[x];t;t&=t-1)u[x]+=s[__builtin_ctz(t)];
   copy(u,u+28,s); if(j>=6)z[i]=z[i]*5000+s[i];
  }
 }
 for(int i=0;i<28;i++){
  Mask l=bit(i),s=l;
  for(int j=0;j<7;j++){
   Mask t=0;
   for(Mask k=l;k;k&=k-1)t|=a[__builtin_ctz(k)];
   l=t&~s;s|=l;
   z[i]=z[i]*32+__builtin_popcount(l);
  }
 }
 for(int j=0;j<4;j++){
  tmp=z;
  for(int i=0;i<28;i++){
   for(Mask k=a[i];k;k&=k-1){
    auto t=tmp[__builtin_ctz(k)];z[i]+=t*(t+72465187);
   }
  }
 }
 return z;
}
int f[28];
bool iso(const Mask *b,Color &c,Color &w,Mask left,Mask freeB){
 if(!left)return true;
 int x=-1; Mask y=0;
 for(Mask k=left;k;k&=k-1){
  int i=__builtin_ctz(k);
  Mask cand=freeB;
  for(Mask l=g[i]&~left;l;l&=l-1)cand&=b[f[__builtin_ctz(l)]];
  if(!cand)return false;
  if(x<0||__builtin_popcount(cand)<__builtin_popcount(y)){x=i;y=cand;}
 }
 while(y){
  int j=__builtin_ctz(y);y&=y-1;
  if(c[x]!=w[j])continue;
  f[x]=j;
  if(iso(b,c,w,left^bit(x),freeB^bit(j)))return true;
 }
 return false;
}
void done(){
 graphs++;
 auto c=refine(g),key=c;
 sort(key.begin(),key.end());
 auto &h=groups[key];
 for(auto &r:h){
  auto w=refine(r.data());
  if(iso(r.data(),c,w,all,all))return;
 }
 h.emplace_back();copy(g,g+28,h.back().begin());
 types++;
 cerr<<"type "<<types<<" at "<<graphs<<endl;
 for(int i=0;i<28;i++)cout<<g[i]<<(i==27?'\n':' ');
 cout.flush();
}
void dfs(int fresh,int last=-1,int lower=0){
 if(!avail){done();return;}
 ++nodes;
 if(nodes%5000000==0)cerr<<nodes<<" "<<graphs<<" "<<(double)clock()/CLOCKS_PER_SEC<<endl;
 int x=last;Mask todo=0,aa=avail;
 if(x<0||!(avail&bit(x))){
  int few=100;
  lower=0;
  for(auto l=avail&(bit(fresh)-1);l;l&=l-1){
   int j=__builtin_ctz(l);
   auto s=allow(j);
   int slack=__builtin_popcount(s)+__builtin_popcount(g[j])-3;
   if(slack<0)return;
   if(slack<few){few=slack;todo=s;x=j;}
  }
  if(few==100)return;
 }else todo=allow(x);
 todo&=(bit(fresh+1)-1)&~(bit(lower)-1);
 while(todo){
  int y=__builtin_ctz(todo);
  todo&=todo-1;
  put(x,y);
  dfs(fresh+(y==fresh),x,y+1);
  g[x]^=bit(y);g[y]^=bit(x);
  avail=aa;
 }
}
int main(){
 avail=all;
 for(int j=1;j<=3;j++)put(0,j);
 for(int j=4;j<22;j++)put((j-2)/2,j);
 put(10,14);
 dfs(22);
 cerr<<nodes<<" "<<graphs<<" "<<(double)clock()/CLOCKS_PER_SEC<<endl;
}
