// Adaptive schedule search using degree-first order.
// Memoize a reduced key for discovery, expand to exact states for the certificate.
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <unordered_map>
#include <vector>
#include <array>
using namespace std;
using U=uint64_t;
using K=__uint128_t;
constexpr int MAX=12;
int n,width,mode;
struct Board {int w[MAX]={},g[MAX]={};};
struct Hash {
 size_t operator()(K k)const{
  U x=U(k)*0x9e3779b97f4a7c15ULL+(U(k>>64)*0xc6a4a7935bd1e995ULL);
  x^=x>>29; x*=0x94d049bb133111ebULL;return x^(x>>31);
 }
};
// Fingerprints guide discovery only. The verifier checks full states.
struct Moves {
 static constexpr U mask=(1ULL<<26)-1;
 U *t=new U[mask+1]();
 size_t used=0;
 U& slot(K key){
  U h=Hash{}(key);
  U tag=(h&~255ULL);if(!tag)tag=256;
  U i=(h^(h>>32))&mask;
  while(t[i]&&(t[i]&~255ULL)!=tag)i=(i+1)&mask;
  return t[i];
 }
 void emplace(K key,int p){
  U tag=Hash{}(key)&~255ULL;
  slot(key)=(tag?tag:256)|p;used++;
 }
 bool count(K key){return slot(key)!=0;}
 int at(K key){U z=slot(key);assert(z);return z&255;}
 size_t size(){return used;}
}win;
constexpr int BITS=27;
U *fail;
long long nn,neg;
int count(int x){return __builtin_popcount(x);}
int first(int x){return __builtin_ctz(x);}
struct View {
 int m,h,p[MAX],nb[MAX]; K key; bool flip;
 // Active players come first, finished players are kept in the original board.
 bool setup(const Board& b,bool prev=false){
  m=h=0;
  int lo=n,hi=0,done=0,need=0,once=0,twice=0;
  int d[MAX],u[MAX],skew=0;
  for(int i=0;i<n;i++){
   d[i]=count(b.g[i]);u[i]=b.w[i]+d[i];
   if(!d[i]){done|=1<<b.w[i];continue;}
   p[m++]=i; h+=d[i]; lo=min(lo,b.w[i]);hi=max(hi,u[i]);
   need|=(1<<u[i])-(1<<b.w[i]);
   int t=(2<<u[i])-(1<<b.w[i]);t|=t>>1;
   twice|=once&t;once|=t;
   skew+=b.w[i]+u[i];
  }
  if(!m)return true;
  need&=~(done|done>>1);
  if(need&~twice)return false;
  flip=skew>(lo+hi)*m||(prev&&skew==(lo+hi)*m);
  unsigned a[MAX],c[MAX];
  for(int z=0;z<m;z++){
   int i=p[z];a[i]=d[i]*16+(flip?hi-u[i]:b.w[i]-lo);
  }
  for(int z=0;z<m;z++){
   int i=p[z];unsigned sum=0;
   for(int v=b.g[i];v;v&=v-1)sum+=a[first(v)]*123456791u;
   c[i]=(a[i]<<24)+(sum>>8);
   int j=z;while(j&&c[p[j-1]]>c[i])p[j]=p[j-1],j--;
   p[j]=i;
  }
  if(flip){
   int v=0;for(int k=lo;k<hi;k++)v=v*2+((need>>k)&1);
   need=v;
  }else need>>=lo;
  // m + missing protections truncated to n-1 bits. Max length 4+11+48+66 = 129.
  // For m=n no finished scores exist; use an implicit need field then.
  key=m;
  if(m<n)key=(key<<(n-1))+need;
  for(int z=0;z<m;z++)key=key*16+(a[p[z]]&15);
  int inv[MAX];
  for(int z=0;z<m;z++)inv[p[z]]=1<<z;
  for(int z=0;z<m;z++){
   int row=0;for(int r=b.g[p[z]];r;r&=r-1)row|=inv[first(r)];
   nb[z]=row;key=(key<<z)+(row&((1<<z)-1));
  }
  // fixed tag above disjoint, possibly overlapping, key lengths
  key|=K(m)<<124;
  h=(m-1)*(m-2)/2-h/2+d[p[0]];
  return true;
 }
};
Board child(Board b,int i,int j){
 b.w[i]++;b.g[i]^=1<<j;b.g[j]^=1<<i;return b;
}
bool solve(const Board& b,const View& v){
 if(!v.m)return true;
 K key=v.key;
 size_t idx=Hash{}(key)&((1ULL<<BITS)-1);
 if(fail[idx]==Hash{}(key))return false;
 if(win.count(key))return true;
 if(win.size()>51000000)throw 1;
 ++nn;
 Board base=b;
 
 // Put active vertices first in exactly the view order. Keep the finished scores.
 int pos=v.m;
 for(int i=0;i<n;i++)if(!b.g[i])base.w[pos]=b.w[i],base.g[pos++]=0;
 for(int i=0;i<v.m;i++)base.w[i]=b.w[v.p[i]],base.g[i]=v.nb[i];
 for(int i=0;i<v.m;i++){
  if(i&&v.h>=width&&count(v.nb[i])>1)break;
  if(i>=2&&v.h>=2&&v.m>=6)break;
  int x=v.p[i];
  bool same=false;
  for(int l=0;l<i;l++)if(b.w[x]==b.w[v.p[l]]&&!((v.nb[i]^v.nb[l])&~((1<<i)|(1<<l))))same=true;
  if(same)continue;
  int used=0;
  for(int r=v.nb[i]&~((2<<i)-1);r;r&=r-1){
   int j=first(r),y=v.p[j];
   bool dup=false;
   for(int t=used;t;t&=t-1){
    int l=first(t);
    if(b.w[y]==b.w[v.p[l]]&&!((v.nb[j]^v.nb[l])&~((1<<j)|(1<<l))))dup=true;
   }
   if(dup)continue;
   used|=1<<j;
   Board a=child(base,i,j),d=child(base,j,i);
   View va,vd;
   if(!va.setup(a,v.flip)||!vd.setup(d,v.flip))continue;
   bool forward=(b.w[x]+b.w[x]+count(b.g[x])>=b.w[y]+b.w[y]+count(b.g[y]));
   if(forward?(solve(a,va)&&solve(d,vd)):(solve(d,vd)&&solve(a,va))){
    win.emplace(key,i*16+j);return true;
   }
  }
 }
 fail[idx]=Hash{}(key);neg++;return false;
}
using Perm=array<unsigned char,MAX>;
struct Record{unsigned char x,y;uint32_t dest[2];Perm map[2];};
vector<Record> out;
unordered_map<K,uint32_t,Hash> ids;
uint32_t emit(const Board& b,bool prev=false){
 View v;assert(v.setup(b,prev));
 if(!v.m)return UINT32_MAX;
 K k=v.flip;
 for(int i=0;i<n;i++)k=k*16+b.w[i];
 for(int i=0;i<n;i++)k=(k<<i)+(b.g[i]&((1<<i)-1));
 auto [it,fresh]=ids.emplace(k,out.size());
 uint32_t id=it->second;
 if(!fresh)return id;
 out.emplace_back();
 Record r{};
 int p=win.at(v.key);
 r.x=v.p[p/16];r.y=v.p[p%16];
 assert(b.g[r.x]>>r.y&1);
 for(int o=0;o<2;o++){
  Board a=o?child(b,r.y,r.x):child(b,r.x,r.y),c;
  Perm q{};
  for(int i=0;i<v.m;i++)q[i]=v.p[i];
  int pos=v.m;
  for(int i=0;i<n;i++)if(!b.g[i])q[pos++]=i;
  // Finished players are immaterial to view tie-breaking.
  for(int i=0;i<n;i++)if(!a.g[q[i]])for(int j=i+1;j<n;j++)if(!a.g[q[j]]&&a.w[q[j]]<a.w[q[i]])swap(q[i],q[j]);
  for(int i=0;i<n;i++){
   r.map[o][q[i]]=i;c.w[i]=a.w[q[i]];
   for(int j=0;j<n;j++)if(a.g[q[i]]>>q[j]&1)c.g[i]|=1<<j;
  }
  r.dest[o]=emit(c,v.flip);
 }
 out[id]=r;
 return id;
}
void send(uint32_t x){for(int k=0;k<4;k++)putchar((x>>(8*k))&255);}
int main(int argc,char**argv){
 assert(argc>=3);n=atoi(argv[1]);width=atoi(argv[2]);assert(n>=2&&n<=MAX);
 fail=new U[1ULL<<BITS]();
 Board b;
 for(int i=0;i<n;i++)b.g[i]=((1<<n)-1)^(1<<i);
 View v;assert(v.setup(b));
 bool found=solve(b,v);
 fprintf(stderr,"found %d nodes %lld neg %lld wins %zu\n",found,nn,neg,win.size());
 if(!found)return 1;
 delete[] fail;
 emit(b);
 fprintf(stderr,"export %zu\n",out.size());
 send(n);send(out.size());
 for(auto &r:out){
  putchar(r.x);putchar(r.y);
  for(int o=0;o<2;o++){send(r.dest[o]);fwrite(r.map[o].data(),1,n,stdout);}
 }
 return fflush(stdout)!=0;
}
