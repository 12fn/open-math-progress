#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <unordered_map>
#include <vector>
using namespace std;
using Board=array<unsigned char,7>;
int total(Board b){return accumulate(b.begin(),b.end(),0);}
int parity(Board b){return accumulate(b.begin(),b.end(),0,bit_xor<int>());}
ostream& operator<<(ostream& os,Board b){ for(int x:b)if(x)os<<x<<" "; return os;}
struct Hash {
 size_t operator()(Board b)const {
  size_t z=0; for(auto x:b)z=z*131+x; return z;
 }
};
unordered_map<Board,int,Hash> pscore;
int solve(Board);
int winning_reply(Board b,int nim) {
 assert(nim);
 int best=999;
 for(int j=0;j<7;j++){
  int old=b[j],y=nim^old;
  if(y<old){
   b[j]=y;
   best=min(best,solve(b)-(old-y));
   b[j]=old;
  }
 }
 assert(best!=999);
 return best;
}
int solve(Board b) {
 sort(b.begin(),b.end());
 auto it=pscore.find(b);
 if(it!=pscore.end())return it->second;
 assert(!parity(b));
 int best=-999;
 for(int i=0;i<7;i++){
  int old=b[i];
  if(i && old==b[i-1])continue;
  for(int y=0;y<old;y++){
   b[i]=y;
   best=max(best,old-y+winning_reply(b,old^y));
  }
  b[i]=old;
 }
 assert(best>=0 && best<=total(b) && best%2==0);
 return pscore[b]=best;
}
int val(Board b){return parity(b)?winning_reply(b,parity(b)):solve(b);}

// Full minimax from scratch in labelled boxes. Prize 256 exceeds entire pot.
// A move scores the immediate take minus the next player's net utility.
int raw(Board b){
 int n=total(b),vol=1;
 for(int x:b)vol*=x+1;
 vector<int> u(vol,-256);
 for(int i=1;i<vol;i++){
  int stride=1, hi=-10000;
  for(int cap:b){
   int x=i/stride%(cap+1);
   for(int d=1;d<=x;d++)hi=max(hi,d-u[i-d*stride]);
   stride*=cap+1;
  }
  u[i]=hi;
 }
 int v=256-abs(u.back());
 assert((u.back()>0)==bool(parity(b)) && abs(v)<=n && (n-v)%2==0);
 return v;
}
Board make(initializer_list<int> l){ Board b{};int i=0;for(int x:l)b[i++]=x;return b;}
void parts(int left,int hi,int target,vector<int>&p,vector<Board>&out){
 if(!left) {
  if(!target && p.size()>=2) {
   assert(p.size()<=5);
   Board v{}; copy(p.begin(),p.end(),v.begin()); out.push_back(v);
  }
  return;
 }
 for(int x=min(left,hi);x>0;--x) {
  p.push_back(x);parts(left-x,x,target^x,p,out);p.pop_back();
 }
}
int main(){
 pscore.reserve(400000);
 pscore[Board{}]=0;
 int stats[2][6]{},least[2]={999,999},small[2]={999,999},drop[2]{},bits[2][7]{};
 ofstream rows("nim.rows");
 for(int a=0;a<=61;a++){
  vector<int> cur;vector<Board> choices; parts(a,a,a,cur,choices);
  if(a>0)assert((choices.size()+1==array<int,6>({1,1,2,5,15,52})[__builtin_popcount(a)]));
  for(int b=a+1;b<=62;b++)for(int c=b+1;c<=63;c++){
   Board g=make({a,b,c});int v=val(g),ix=!!parity(g),best=-999,counts[3]{};
   for(Board p:choices){
    p[5]=b;p[6]=c;
    int w=val(p);best=max(w,best);counts[1+(w>v)-(w<v)]++;
    if(g==make({31,42,53})){
     if(p[4])assert(w==94);
     if(p[0]==16 && p[1]==15)assert(w==102);
    }
   }
   rows<<a<<" "<<b<<" "<<c<<" "<<v<<" "<<best;
   for(int x:counts)rows<<" "<<x;
   for(Board p:choices){p[5]=b;p[6]=c;if(val(p)==best){p[5]=p[6]=0;rows<<" | "<<p;}}
   rows<<"\n";
   if(!a)continue;
   int *s=stats[ix];s[0]++;
   if(choices.empty())continue;
   s[1]++;s[2]+=choices.size();s[4+(best>v)-(best<v)]++;
   if(best<v){
    int r=__builtin_popcount(a);bits[ix][r]++;
    least[ix]=min(least[ix],total(g));small[ix]=min(small[ix],c);drop[ix]=max(drop[ix],v-best);
    if(!ix||r>2||total(g)<=55 || v-best>=12)cout<<g<<"V "<<v<<" -> "<<best<<"\n";
   }
   if(g==make({31,42,53}))cout<<g<<v<<" "<<best<<" "<<counts[0]<<" "<<counts[1]<<" "<<counts[2]<<"\n";
  }
 }
 for(int i:{0,1}){
  cout<<(i?"N":"P");for(int x:stats[i])cout<<" "<<x;
  cout<<" min total, c, max drop "<<least[i]<<" "<<small[i]<<" "<<drop[i]<<" bits:";
  for(int x:bits[i])cout<<" "<<x;
  cout<<"\n";
 }
 ofstream out("nim.p");
 cout<<"P states "<<pscore.size()<<"\n";
 for(auto [b,u]:pscore)out<<total(b)<<" "<<(total(b)-u)/2<<" "<<b<<"\n";
 for(Board b:{make({12,20,24}),make({4,8,20,24}),make({24,40,48}),make({8,16,40,48}),make({24,41,49}),make({8,16,41,49}),make({17,18,20}),make({1,16,18,20}),make({3,4,7}),make({1,2,4,7}),make({3,5,6}),make({1,2,5,6}),make({33,34,36}),make({1,32,34,36}),make({0,1,3}),make({12,20,32}),make({4,8,20,32}),make({61,62,63}),make({31,42,53}),make({15,16,42,53})}){
  int v=raw(b);assert(v==val(b));cout<<"raw "<<b<<"V "<<v<<" W "<<(total(b)-v)/2<<"\n";
 }
 int n=0;
 for(int x=0;x<=6;x++)for(int y=0;y<=6;y++)for(int z=0;z<=6;z++)for(int w=0;w<=6;w++){
  auto b=make({x,y,z,w});assert(raw(b)==val(b));n++;
 }
 mt19937 gen(832);
 for(int i=0;i<500;i++){
  Board b{};int d=1+gen()%7;
  for(int j=0;j<d;j++)b[j]=gen()%(d<=3?24:5);
  if(i%3==0)b[0]^=parity(b);
  assert(raw(b)==val(b));n++;
 }
 cout<<"extra raw "<<n<<"\n";
}
