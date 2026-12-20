#include <bits/stdc++.h>
using namespace std;
using U=unsigned;
U rowsB[14],met[14],used;
int degreeB[14],kinds[15][14];
long long out,nodesB;
using W=uint64_t;
struct Rep {
 array<U,28> nb;
 array<W,28> z;
 W init(){
  fill(nb.begin(),nb.end(),0);
  for(int i=0;i<14;i++){
   nb[i]=rowsB[i]<<14;
   for(U r=rowsB[i];r;r&=r-1)nb[14+__builtin_ctz(r)]|=1u<<i;
  }
  W key=0;
  for(int i=0;i<28;i++){
   U mask=0;
   for(U r=nb[i];r;r&=r-1)mask|=nb[__builtin_ctz(r)];
   int n=0;
   for(U r=mask;r;r&=r-1)for(U s=nb[__builtin_ctz(r)];s;s&=s-1)
     n+=__builtin_popcount(mask&nb[__builtin_ctz(s)]);
   z[i]=n+6143;
  }
  for(int it=0;it<6;it++){
   auto t=z;
   for(int i=0;i<28;i++){
    W c=t[i]*443;
    for(U r=nb[i];r;r&=r-1)c+=t[__builtin_ctz(r)];
    z[i]=c*0x9e3779b97f4a7c15ULL;z[i]^=z[i]>>27;
   }
  }
  for(auto a:z)key+=a;
  return key;
 }
};
unordered_multimap<W,Rep> done;
int mapping[28];
bool match(Rep &a,const Rep &b,U left,U right){
 if(!left)return true;
 int x=-1;U cand=0;
 for(U r=left;r;r&=r-1){
  int i=__builtin_ctz(r);U mask=right;
  for(U t=a.nb[i]&~left;t;t&=t-1)mask&=b.nb[mapping[__builtin_ctz(t)]];
  if(!mask)return false;
  if(x<0||__builtin_popcount(mask)<__builtin_popcount(cand)){x=i;cand=mask;}
  if(__builtin_popcount(mask)==1)break;
 }
 for(U r=cand;r;r&=r-1){
  int y=__builtin_ctz(r);
  if(a.z[x]!=b.z[y])continue;
  mapping[x]=y;
  if(match(a,b,left^(1u<<x),right^(1u<<y)))return true;
 }
 return false;
}
inline void census(){
 ++out;
 Rep a;
 W key=a.init();
 auto [l,h]=done.equal_range(key);
 for(;l!=h;l++)if(match(a,l->second,(1<<28)-1,(1<<28)-1))return;
 done.emplace(key,a);
 for(int i=0;i<14;i++)cout<<rowsB[i]<<(i==13?'\n':' ');
 if(done.size()%100==0)cerr<<out<<" "<<done.size()<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
void line(int x,int start,int rem,U current,int end){
 if(rem==0){
  ++nodesB;
  if(x){
   auto diff=rowsB[x-1]^current;
   if(!diff||!((diff&-diff)&rowsB[x-1]))return;
  }
  if(x==13){rowsB[x]=current;census();return;}
  int least=0;
  for(;least<14 && degreeB[least]==3;least++);
  rowsB[x]=current;
  for(int i=0;i<14;i++)kinds[x+1][i]=kinds[x][i]*2+((current>>i)&1);
  for(U m=current;m;m&=m-1)met[__builtin_ctz(m)]|=(current^(m&-m));
  line(x+1,least,3,0,end);
  for(U m=current;m;m&=m-1)met[__builtin_ctz(m)]^=(current^(m&-m));
  return;
 }
 for(int j=start;j<=min(end,14-rem);j++){
  if(j>start&&kinds[x][j]==kinds[x][j-1])continue;
  if(degreeB[j]<3&&!(met[j]&current)){
   degreeB[j]++;
   line(x,j+1,rem-1,current|(1<<j),end+(j==end));
   degreeB[j]--;
  }
  if(degreeB[j]<x-10)break;
  if(rem==3)break;
 }
}
int main(){
 line(0,0,3,0,0);
 cerr<<nodesB<<" "<<out<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
