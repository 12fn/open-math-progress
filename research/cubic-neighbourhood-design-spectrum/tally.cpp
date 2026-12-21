// Labelled census of graphs meeting the local conditions.
// Initial cycle and its outside neighbours fixed pointwise.
#include "defs.hpp"
#include <string>
#include <iostream>
using Big=__uint128_t;
string decimal(Big n){return n?decimal(n/10)+char('0'+n%10):"";}
Graph a;
U rings[1024],cores[1024];
int girth;
long long calls;
bool good(int r){
 for(int i=0;i<r;i++){
  U nb=0;int attached=0;
  each(v,cores[i]){
   U t=a[v]&~cores[i];
   if(popcount(a[v]&cores[i])>2)attached++;
   if(nb&t)return false;
   nb|=t;
  }
  if(attached!=2)return false;
  each(v,nb)if(a[v]&nb)return false;
 }
 return true;
}
bool addRing(U s,int& n,int& r){
 for(int j=n-1;j>=0;j--){
  U k=s|rings[j];int len=popcount(k);
  if(len<9)return false;
  if(len==9){
   if(cores[0]==k&&r)continue;
   assert(r<1024);
   cores[r++]=k;
  }
 }
 assert(n<1024);rings[n++]=s;return true;
}
// Work from both endpoints. The simple path before adding xy has
// length 4,5,6 or 7. Split after traversing three edges from x.
bool join(int x,int y,int& n,int& r){
 U u=a[y],v=adj(a,u)&~bit(y),w=adj(a,v)&~u,t=adj(a,w)&~v;
 if(((u|v|w)&bit(x)) || (girth==6 && (t&bit(x))))return false;
 U cone=u|v|w|t;
 each(i,a[x])each(j,a[i]&~bit(x))each(k,a[j]&~bit(i)&cone){
  U p=bit(x)|bit(i)|bit(j)|bit(k)|bit(y);
  if((a[k]&bit(y))&&!addRing(p,n,r))return false;
  each(l,a[k]&~p&(u|v|w)){
   U q=p|bit(l);
   if((a[l]&bit(y))&&!addRing(q,n,r))return false;
   each(b,a[l]&~q&(u|v)){
    U z=q|bit(b);
    if((a[b]&bit(y))&&!addRing(z,n,r))return false;
    each(c,a[b]&~z&u)if(!addRing(z|bit(c),n,r))return false;
   }
  }
 }
 return true;
}
void setlink(int x,int y){
 a[x]^=bit(y);a[y]^=bit(x);
}
Big walk(U singles,U doubles,int begin,int n,int r,int must=-1,int low=0){
 calls++;
 if(!singles && !doubles)return begin==28;
 int x=must;
 if(x<0)x=countr_zero(doubles?doubles:singles);
 U free=(singles|doubles)&~(bit(low)-1)&~bit(x);
 int z=28-begin;
 bool single=singles&bit(x);
 U st=singles&~bit(x),dt=doubles&~bit(x);
 Big ans=0;
 while(free){
  int y=countr_zero(free);
  U equiv=bit(y);
  if(singles&bit(y))equiv|=free&singles&a[countr_zero(a[y])];
  free&=~equiv;
  int p=n,q=r;
  if(!join(x,y,p,q))continue;
  setlink(x,y);
  if(good(q)){
   U d=dt^bit(y);
   if(single)d|=bit(x);
   ans+=popcount(equiv)*walk(st&~bit(y),d,begin,p,q,single?x:-1,single?y+1:0);
  }
  setlink(x,y);
 }
 int need=1+int(single);
 if(z>=need){
  U b=st;
  for(int j=0;j<need;j++){setlink(x,begin+j);b|=bit(begin+j);}
  if(good(r))ans+=(single?z*(z-1)/2:z)*walk(b,dt,begin+need,n,r);
  for(int j=0;j<need;j++)setlink(x,begin+j);
 }
 return ans;
}
int main(int argc,char **argv){
 assert(argc==2);girth=atoi(argv[1]);
 for(int i=0;i<girth;i++){
  setlink(i,(i+1)%girth);
  setlink(i,i+girth);
 }
 rings[0]=bit(girth)-1;
 auto v=walk(bit(2*girth)-bit(girth),0,2*girth,1,0);
 cout<<girth<<" "<<decimal(v)<<" "<<calls<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
