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
    assert(v.size()<=8);
    focus=first=c;tiles=move(v);
    for(auto &a:tiles){sort(a.begin(),a.end());first=min(first,a[0]);}
    trans.assign(ns.size(),-1);stamp++;
    return step(u);
  }
};

struct Join {
 ZDD left,right;
 vector<int> band;
 vector<__uint128_t> holes[4096];
 struct Saved{int u=0,v=0,x=0; __uint128_t mask=0;};
 vector<Saved> failed;
 Join():failed(1<<24){}
 long long calls=0;
 bool go(int u,int v,int p,__uint128_t m=0){
    if(!u||!v)return false;
    if(p==(int)band.size())return u==1&&v==1;
    int x=band[p];auto a=left.ns[u],b=right.ns[v];
    if(a.var<x||b.var<x)abort();
    int key=(p+(m<<12)+(m>>20))&0x7fffffff;
    auto &f=failed[left.bucket(u,v,key)&(failed.size()-1)];
    if(f.u==u&&f.v==v&&f.x==p&&f.mask==m)return false;
    if(++calls%20000000==0)cerr<<"visits "<<calls<<" "<<p<<" "<<clock()*.000001<<endl;
    int l=a.var==x?a.lo:u,h=b.var==x?b.lo:v;
    if(m&1){
      if(go(l,h,p+1,m>>1))return true;
    }else{
      if(a.var==x&&go(a.hi,h,p+1,m>>1))return true;
      if(b.var==x&&go(l,b.hi,p+1,m>>1))return true;
      for(auto t:holes[p])if(!(t&m)&&go(l,h,p+1,(t|m)>>1))return true;
    }
    f={u,v,p,m};return false;
 }
};
int main(int argc,char**argv){
 if(argc!=5)return 2;
 int w=atoi(argv[1]),W=atoi(argv[2]),d=atoi(argv[3]);
 int H=atoi(argv[4]);int cut=W-H-d;assert(W<64&&w>0&&W>w&&d>=W-w&&H>=4&&H<=15&&cut>=0);
 auto in=[&](int x,int y){return x>=0&&x<W&&y>=0&&y<W&&((W==41&&w==36?W-1-x:x)<w||y<w);};
 Join q;
 auto var=[&](int x,int y){return x*64+y;};
 int ids[2]={1,1};
 for(int side:{0,1}){
   auto order=[&](int x,int y){return (side?y:W-1-y)*64+x;};
   map<int,int> coords;map<int,vector<array<int,6>>> by;
   vector<array<int,6>> inside;
   for(int x=0;x<W;x++)for(int y=0;y<W;y++)if(in(x,y)){
     if(!side&&cut<=y&&y<cut+H)q.band.push_back(var(x,y));
     if(side?y<cut:y>=cut+H)coords[order(x,y)]=var(x,y);
     for(int v:{0,1})for(int dir:{-1,1})for(int t:{1,3}){
       int mn=INT_MAX;array<int,6> a;bool ok=true,mid=true;
       for(int k=0;k<6;k++){
         int i=k==5?t:k,j=k==5?dir:0;int X=x+(v?j:i),Y=y+(v?i:j);
         if(!in(X,Y)){ok=false;break;}
         mn=min(mn,order(X,Y));a[k]=var(X,Y);mid&=Y>=cut&&Y<cut+H;
       }
       if(ok)by[mn].push_back(a);
       if(ok&&mid)inside.push_back(a);
     }
   }
   ZDD &z=side?q.right:q.left;int &root=ids[side],r=-1;
   for(auto [i,c]:coords){
     if(i/64!=r){
       r=i/64;
       if(z.ns.size()>6000000)root=z.gc(root);
       cerr<<w<<" "<<W<<" "<<side<<" "<<r<<" "<<z.ns.size()<<" "<<clock()*.000001<<endl;
     }
     root=z.apply(root,c,by[i]);if(!root)break;
     if(z.ns.size()>25000000)root=z.gc(root);
   }
   root=z.gc(root);
   vector<U> count(z.ns.size()); count[1]=1;
   for(int j=2;j<int(z.ns.size());j++)count[j]=count[z.ns[j].lo]+count[z.ns[j].hi];
   cout<<count[root]<<" "<<flush;
   cerr<<"end side "<<side<<" "<<z.ns.size()<<" "<<clock()*.000001<<endl;
   if(!root){cout<<"NO"<<endl;return 0;}
   if(!side){
     for(auto a:inside){
        sort(a.begin(),a.end());
        int base=lower_bound(q.band.begin(),q.band.end(),a.front())-q.band.begin();
        __uint128_t mask=0;
        for(int c:a){
           int j=lower_bound(q.band.begin(),q.band.end(),c)-q.band.begin();
           assert(j-base<128);mask|=__uint128_t(1)<<(j-base);
        }
        q.holes[base].push_back(mask);
     }
   }
 }
 cout<<(q.go(ids[0],ids[1],0)?"YES":"NO")<<endl;
}
