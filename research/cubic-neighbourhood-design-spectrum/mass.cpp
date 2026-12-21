// Independent calculation of orbit sizes and a check of the generator output.
#include "defs.hpp"
#include <unordered_map>
#include <iostream>
#include <fstream>
using W=uint64_t;
using Big=__uint128_t;
string decimal(Big n){return n?decimal(n/10)+char('0'+n%10):"";}
struct Data{
 Graph a;
 Graph color;
 W signature(){
  for(int i=0;i<28;i++){
   U q[28]={};q[i]=1;U t=0;
   for(int j=1;j<=10;j++){
    U r[28]={};
    for(int k=0;k<28;k++)each(v,a[k])r[k]+=q[v];
    copy(r,r+28,q);t=t*257+q[i];
   }
   color[i]=t;
  }
  for(int j=0;j<3;j++){
   Graph tmp=color;
   for(int k=0;k<28;k++){
    each(i,a[k])color[k]+=tmp[i]*(17+tmp[i]);
    color[k]=color[k]*67407813;
   }
  }
  W s=0;for(U x:color)s+=W(x)*x;return s;
 }
};
unordered_multimap<W,Data> buckets;
int f[28];U ok[28];
long long countmaps(const Graph &a,const Graph &b,int j,U spare){
 if(j==28)return 1;
 U poss=ok[j]&spare;
 each(i,a[j]&(bit(j)-1))poss&=b[f[i]];
 long long n=0;
 each(i,poss){
  f[j]=i;
  n+=countmaps(a,b,j+1,spare^bit(i));
 }
 return n;
}
long long iso(const Data& x,const Data& y){
 for(int i=0;i<28;i++){
  U t=0;
  for(int j=0;j<28;j++)if(x.color[i]==y.color[j])t|=bit(j);
  if(!t)return 0;
  ok[i]=t;
 }
 return countmaps(x.a,y.a,0,all);
}
int girth,n;
Big total;
vector<U> cyc;
int roots;
void paths(const Graph& a,int s,int x,int prev,int first,U seen,int len){
 if(first<x && (a[x]&bit(s))){
  assert(len>=girth);roots+=len==girth;
  for(U c:cyc){
   U b=c|seen;
   assert(popcount(b)>=9);
   if(popcount(b)==9){
    U t=adj(a,b)&~b;
    assert(popcount(t)==7&&!(adj(a,t)&t));
   }
  }
  cyc.push_back(seen);
 }
 if(len<8)each(y,a[x]&~seen&~(bit(s)-1))if(int(y)!=prev)
  paths(a,s,y,x,first,seen|bit(y),len+1);
}
void process(Data &x){
 auto& a=x.a;
 for(int i=0;i<28;i++){
  assert(a[i]<=all && popcount(a[i])==3 && !(a[i]&bit(i)));
  each(j,a[i])assert(a[j]&bit(i));
 }
 U component=bit(0);
 for(int j=1;j<28;j++)component|=adj(a,component);
 assert(component==all);
 for(int j=0;j<girth;j++){
  assert(a[j]&bit((j+1)%girth));
  assert(a[j]&bit(j+girth));
 }
 cyc.clear();roots=0;
 for(int i=0;i<28;i++)each(j,a[i]&~(bit(i)-1))paths(a,i,j,i,j,bit(i)|bit(j),2);
 assert(roots>0);
 W sig=x.signature();
 auto [l,h]=buckets.equal_range(sig);
 for(;l!=h;l++)assert(!iso(x,l->second));
 long long aut=iso(x,x);assert(aut>0);
 buckets.emplace(sig,x);
 Big v=2*girth*roots;
 for(int i=2;i<=28-2*girth;i++)v*=i;
 assert(v%aut==0);
 total+=v/aut;
 n++;
}
int main(int argc,char**argv){
 girth=atoi(argv[1]);
 for(int i=2;i<argc;i++){
  ifstream in(argv[i]);assert(in);
  while(in>>ws&&in.peek()!=EOF){
   Data x;
   for(auto& z:x.a)assert(in>>z);
   process(x);
  }
 }
 cout<<girth<<" "<<n<<" "<<decimal(total)<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
