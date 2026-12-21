#include "defs.hpp"
#include <unordered_map>
#include <string>
#include <cstring>
using W=uint64_t;
Graph g;
int girth;
long long leaves,types,nodes,edges,shard,mod=1,res=0;
struct Representative{
 Graph a;
 array<W,28> col;
};
unordered_multimap<W,Representative> seen;
int im[28];
bool iso(const Representative &r,const Representative &t,U left=all,U right=all){
 if(!left)return true;
 int x=countr_zero(left);U y=right;
 each(k,r.a[x]&~left)y&=t.a[im[k]];
 each(j,y)if(r.col[x]==t.col[j]){
  im[x]=j;
  if(iso(r,t,left^bit(x),right^bit(j)))return true;
 }
 return false;
}
FILE* dest;
void finish(){
 leaves++;
 Representative r; r.a=g;
 for(int i=0;i<28;i++){
  U q=adj(g,g[i])^bit(i),v=adj(g,q);
  r.col[i]=popcount(q&v)*100+popcount(v);
 }
 for(int k=0;k<6;k++){
  auto b=r.col;
  for(int i=0;i<28;i++){
   W v=b[i]*73;
   each(j,g[i])v+=b[j];
   v*=0xa8d323f0b1553ac3ULL;r.col[i]=v^(v>>29);
  }
 }
 W key=accumulate(r.col.begin(),r.col.end(),W(0));
 auto [l,h]=seen.equal_range(key);
 for(;l!=h;l++)if(iso(r,l->second))return;
 seen.emplace(key,r);
 types++;
 if(types%10000==1){
  if(dest)assert(fclose(dest)==0);
  char fn[100];
  snprintf(fn,sizeof fn,"census/g%d-%04lld",girth,types/10000);
  dest=fopen(fn,"w");assert(dest);
 }
 show(g,dest);
 if(types%100000==0)fprintf(stderr,"%lld types at %lld leaves %lld prefixes %.2fs\n",types,leaves,shard,double(clock())/CLOCKS_PER_SEC);
}
U cycles[1024],dense[1024];int nc,nd;
bool cycle(U s){
 for(int i=0;i<nc;i++){
  U t=cycles[i]|s;
  if(popcount(t)>9)continue;
  if(popcount(t)<9)return false;
  // The two cycles must share at least one vertex.
  assert(nd<1024);dense[nd++]=t;
 }
 assert(nc<1024);cycles[nc++]=s;
 return true;
}
bool check(){
 for(int i=nd-1;i>=0;i--){
  U t=dense[i];
  U y=adj(g,t)&~t;
  int tot=0;
  each(j,t)tot+=popcount(g[j]);
  if(20+popcount(y)!=tot || (adj(g,y)&y))return false;
 }
 return true;
}
U ball(U s){return s|adj(g,s);}
U reach[8];
bool extend(int x,int y,U used,int k){
 U cand=g[x]&~used&reach[k-1];
 if(cand&bit(y)){
  if(!cycle(used|bit(y)))return false;
  cand^=bit(y);
 }
 each(j,cand)if(!extend(j,y,used|bit(j),k-1))return false;
 return true;
}
bool legal(int x,int y){
 reach[0]=bit(y);
 for(int i=1;i<girth;i++)reach[i]=ball(reach[i-1]);
 if(reach[girth-2]&bit(x))return false;
 for(int i=girth;i<=6;i++)reach[i]=all;
 return extend(x,y,bit(x),7);
}
void put(int x,int y){g[x]|=bit(y);g[y]|=bit(x);}
void del(int x,int y){g[x]^=bit(y);g[y]^=bit(x);}
int depth=0,split=16;
long long at[44];
void dfs(int fresh,U open,int row=-1,int low=0){
 if(!open){finish();return;}
 if(depth==split&&shard++%mod!=res)return;
 nodes++;at[depth]++;
 int x=row;
 if(row<0){
  U old=open&(bit(fresh)-1);
  if(!old)return;
  x=countr_zero(old);
  each(j,old)if(popcount(g[j])==2){x=j;break;}
 }
 int d=popcount(g[x]);
 U near=bit(x);for(int i=1;i<girth-1;i++)near=ball(near);
 U can=open&~near&~(bit(low)-1);
 if(popcount(can)<3-d)return;
 U twins=0;
 each(j,can&(bit(fresh+1)-1)){
  if(popcount(g[j])==1){
   if(twins&g[j])continue;
   twins|=g[j];
  }
  int c=nc,r=nd;
  edges++;
  if(j==U(fresh)||legal(x,j)){
   put(x,j);
   if(check()){
    U o=open;
    if(popcount(g[j])==3)o^=bit(j);
    depth++;
    if(d==2)dfs(fresh+(j==U(fresh)),o^bit(x));
    else dfs(fresh+(j==U(fresh)),o,x,j+1);
    depth--;
   }
   del(x,j);
  }
  nc=c;nd=r;
 }
}
int main(int argc,char**argv){
 girth=atoi(argv[1]);assert(girth==5||girth==6);
 if(argc>3){mod=atoll(argv[2]);res=atoll(argv[3]);}
 if(argc>4)split=atoi(argv[4]);
 for(int i=0;i<girth;i++){put(i,(i+1)%girth);put(i,i+girth);}
 cycles[nc++]=bit(girth)-1;
 dfs(2*girth,all^(bit(girth)-1));
 if(dest)assert(fclose(dest)==0);
 fprintf(stderr,"girth %d split %d %lld / %lld of %lld total, %lld nodes %lld edges %lld leaves %lld types time %.4f\n",girth,split,res,mod,shard,nodes,edges,leaves,types,double(clock())/CLOCKS_PER_SEC);
 for(int i=0;i<=28;i++)fprintf(stderr,"%lld ",at[i]);
 fprintf(stderr,"\n");
}
