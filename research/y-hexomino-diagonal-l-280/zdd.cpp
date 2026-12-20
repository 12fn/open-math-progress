#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
const int SIZE=1<<26;
struct Node{int var,lo,hi;};
struct Cache{int a,b,z;};
struct ZDD {
  vector<Node> ns;
  vector<int> idx;
  vector<Cache> cache;
  vector<int> trans;
  int first,focus;
  vector<array<int,6>> tiles;
  ZDD(): idx(SIZE),cache(SIZE>>2){
    ns.reserve(SIZE);
    ns.push_back({INT_MAX,0,0});ns.push_back({INT_MAX,1,1});
  }
  unsigned bucket(int x,int y,int z){
    U h=x*0xae3f342a1c5467e9ULL+y*0xab524165ae321567ULL+z*0xbf58476d1ce4e5b9ULL;
    return (h^(h>>32))&(SIZE-1);
  }
  int make(int x,int l,int h){
    if(!h)return l;
    unsigned k=bucket(x,l,h);
    for(;idx[k];k=(k+1)&(SIZE-1)){
       auto t=ns[idx[k]];
       if(t.var==x&&t.lo==l&&t.hi==h)return idx[k];
    }
    if(ns.size()>SIZE*0.8){cerr<<"cap reached"<<endl;exit(2);}
    idx[k]=ns.size();ns.push_back({x,l,h});return idx[k];
  }
  int add(int u,int v){
    if(u==v||!v)return u;
    if(!u)return v;
    if(u>v)swap(u,v);
    auto &c=cache[bucket(u,v,0)&(cache.size()-1)];
    if(c.a==u&&c.b==v)return c.z;
    auto a=ns[u],b=ns[v];int z;
    if(a.var<b.var)z=make(a.var,add(a.lo,v),a.hi);
    else if(a.var>b.var)z=make(b.var,add(u,b.lo),b.hi);
    else z=make(a.var,add(a.lo,b.lo),add(a.hi,b.hi));
    c={u,v,z};return z;
  }
  int take(int u,int tag,const int *p,int n){
    if(!u||!n)return u;
    auto a=ns[u];int x=p[0];
    auto &c=cache[bucket(u,tag-n,0)&(cache.size()-1)];
    if(c.a==u&&c.b==tag-n)return c.z;
    int z;
    if(a.var<x) z=make(a.var,take(a.lo,tag,p,n),take(a.hi,tag,p,n));
    else if((tag%128)==-8)z=a.var==x?a.hi:0;
    else{
      z=take(a.var==x?a.lo:u,tag,p+1,n-1);
      if(x!=focus)z=make(x,0,z);
    }
    c={u,tag-n,z};return z;
  }
  int stamp=2;
  int step(int u){
    if(!u)return 0;
    int &z=trans[u];
    if(z>=0)return z;
    auto a=ns[u];
    if(a.var<first)return z=make(a.var,step(a.lo),step(a.hi));
    // positive column branch with focus covered
    int l=take(u,-stamp*128-8,&focus,1);
    int t=-stamp*128-16;
    for(auto &tile:tiles){
       l=add(l,take(u,t,tile.data(),6));t-=8;
    }
    return z=l;
  }
  int gc(int rt){
    vector<int> mv(ns.size());
    mv[1]=1;
    function<void(int)> mark=[&](int u){
       if(u<2||mv[u])return;
       mv[u]=1;mark(ns[u].lo);mark(ns[u].hi);
    };mark(rt);
    fill(idx.begin(),idx.end(),0);
    fill(cache.begin(),cache.end(),Cache{});
    int sz=2;
    for(int i=2;i<int(ns.size());i++)if(mv[i]){
       auto a=ns[i];mv[i]=sz;
       ns[sz]={a.var,mv[a.lo],mv[a.hi]};
       unsigned k=bucket(a.var,mv[a.lo],mv[a.hi]);
       while(idx[k])k=(k+1)&(SIZE-1);
       idx[k]=sz++;
    }
    ns.resize(sz);return mv[rt];
  }
  int apply(int u,int c,vector<array<int,6>> v){
    if(v.size()>8)abort();
    focus=first=c;tiles=move(v);
    for(auto &a:tiles){sort(a.begin(),a.end());first=min(first,a[0]);}
    trans.assign(ns.size(),-1);stamp++;
    return step(u);
  }
};
int main(int argc,char**argv){
 if(argc!=4)return 2;
 int w=atoi(argv[1]),W=atoi(argv[2]),method=atoi(argv[3]);
 if(w<1||w>=W||W>=64||method<0||method>1)return 2;
 auto in=[&](int x,int y){return x>=0&&x<W&&y>=0&&y<W&&(x<w||y<w);};
 auto order=[&](int x,int y){return (method?W-1+y-x:W-1-y)*64+x;};
 auto var=[&](int x,int y){return x*64+y;};
 map<int,int> coords;
 map<int,vector<array<int,6>>> by;
 for(int x=0;x<W;x++)for(int y=0;y<W;y++)if(in(x,y)){
   coords[order(x,y)]=var(x,y);
   // The degree-three cell is (x,y). Rotate the branch about it.
   for(int dx:{-1,0,1})for(int dy:{-1,0,1})if(dx*dx+dy*dy==1)
   for(int turn:{-1,1}){
     int mn=INT_MAX;array<int,6> a;bool ok=true;
     for(int k=-1;k<=4;k++){
       int X=x+(k==4?turn*dy:k*dx),Y=y+(k==4?-turn*dx:k*dy);
       if(!in(X,Y)){ok=false;break;}
       mn=min(mn,order(X,Y));a[k+1]=var(X,Y);
     }
     if(ok)by[mn].push_back(a);
   }
 }
 ZDD z;int root=1,r=-1;
 for(auto [i,c]:coords){
   if(i/64!=r){
     r=i/64;
     if(z.ns.size()>5000000)root=z.gc(root);
     vector<U> ways(z.ns.size());ways[1]=1;
     for(int j=2;j<int(z.ns.size());j++)ways[j]=ways[z.ns[j].lo]+ways[z.ns[j].hi];
     cout<<ways[root]<<" ";
   }
   root=z.apply(root,c,by[i]);if(!root)break;
   if(z.ns.size()>25000000)root=z.gc(root);
 }
 cout<<(root?"YES":"NO")<<endl;
}
