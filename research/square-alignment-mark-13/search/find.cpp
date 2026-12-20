// Optional discovery program. Usage: find certificates/strips [job-index]
// Search a single job, or visit groups of jobs until the first witness.
// The full signed-shift check is independent of the weighted pruning test.
#include <algorithm>
#ifdef NDEBUG
#error This checker requires assertions
#endif
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
using U = uint64_t;
using I = int64_t;
constexpr int n=13,N=169;
constexpr int cell(int i){
 for(int d=0;d<25;d++)for(int a=max(0,d-12);a<=min(12,d);a++)
    if(i--==0)return a*13+d-a;
 return -1;
}
// Positions on the anti-diagonal of sum d are ordered by row.
constexpr int place(int r,int c){
 int d=r+c;
 return (d<=12 ? d*(d+1)/2 : N-(25-d)*(26-d)/2)+r-max(0,d-12);
}
constexpr int off(int t,int b){return (t?5:4)*b;}
constexpr int slot(int t,int p){
 int r=p/13,c=p%13;
 if(t==0)swap(r,c);
 return off(t,r)+c%(t&&r!=12?5:4);
}
constexpr int mask(int t,int b){return (1<<(off(t,b+3)-off(t,b)-(t&&b==10)))-1;}
constexpr U bit(int t,int p){return U(1)<<slot(t,p);}
struct Table{vector<U> v;};
Table T[N][2][11];
I weight[13][13],coef[N+1][N],W,offset,cap;
int pos[N];
void build(istream& in){
 for(int i=0;i<N;i++){
   int p=cell(i);
   assert(p>=0 && p<N); pos[p]=i;
   assert(place(p/13,p%13)==i);
 }
 int count;in>>count;assert(in&&count>0&&count<=10);
 for(int k=0;k<count;k++){
   int a,b;I v;in>>a>>b>>v;
   assert(in&&0<a&&a<=4&&b>=0&&b<=a&&a+b<=4&&v>=0&&v<=10000000&&!weight[a][b]);
   weight[a][b]=v;W+=v*4*(a==b||!b?2:4);
 }
 assert(W>0);
 offset=N*W/2;
 for(int i=0;i<N;i++){
  coef[N][i]+=W/2;
  for(int j=0;j<i;j++){
    int a=abs(i/13-j/13),b=abs(i%13-j%13);
    I v=weight[max(a,b)][min(a,b)];
    offset-=v;
    coef[N][i]-=v;coef[N][j]-=v;coef[i][j]-=v;
  }
 }
 cap=offset-58*W;
 for(int t=0;t<2;t++)for(int b=0;b<11;b++){
  int t0,b0,L;in>>t0>>b0>>L;
  assert(in&&t0==t&&b0==b&&L>0&&L<=800);
  vector<int> sites;
  for(int i=0;i<N;i++){
    int p=cell(i),a=t?p/13:p%13;
    if(a>=b&&a<b+3)sites.push_back(p);
  }
  assert(sites.size()==39);
  vector<pair<int,I>> edges[N];
  const int shift=off(t,b),d=mask(t,b)+1;
  auto local=[&](int p){
    int j=slot(t,p)-shift;
    assert(j>=0 && j<16 && (1<<j)<d);
    return 1<<j;
  };
  for(int z=0;z<L;z++){
    int i,j;I v;in>>i>>j>>v;
    assert(in&&0<=j&&j<i&&i<=N&&v>=-100000000&&v<=100000000);
    coef[i][j]-=v;
    assert(find(sites.begin(),sites.end(),j)!=sites.end());
    if(i==N)edges[j].emplace_back(0,-v);
    else{
      assert(find(sites.begin(),sites.end(),i)!=sites.end());
      if(pos[i]>pos[j])swap(i,j);
      // Pixel i must still occupy its slot just before j.
      for(int k=pos[i]+1;k<pos[j];k++)assert(slot(t,cell(k))!=slot(t,i));
      edges[j].emplace_back(local(i),v);
    }
  }
  vector<I> f(d),g(d);
  reverse(sites.begin(),sites.end());
  for(int p:sites){
    auto& v=T[pos[p]][t][b].v;v.resize(d);
    int s=local(p);
    for(int k=0;k<d;k++){
      I u=0;
      for(auto [m,c]:edges[p])u+=(m&k)?-c:c;
      I a=f[k&~s]+u, e=f[k|s]-u;
      g[k]=max(a,e);
      I l=g[k]-a,r=g[k]-e;
      assert(max(l,r)<(I(1)<<28));
      v[k]=U(l)+(U(r)<<32);
    }
    f.swap(g);
  }
  cap+=f[0];
 }
 for(auto& row:coef)for(I a:row)assert(a==0);
 assert(cap>=0&&cap<(1<<28));
 cout<<"W "<<W<<" constant "<<offset<<" slack "<<cap<<" ratio "<<double(cap)/W<<endl;
}
struct Grid {
 U v[3]={};
 void set(int i,int x){
   v[i/64]=(v[i/64]&~(U(1)<<(i%64)))|(U(x)<<(i%64));
 }
 int get(int i)const{return (v[i/64]>>(i%64))&1;}
 int dist(int a,int b)const{
   int d=0;
   for(int i=0;i<N;i++)if(get(i)){
     int r=i/13+a,c=i%13+b;
     if(r<0||c<0||r>=13||c>=13||!get(r*13+c))d++;
   }
   return d;
 }
 I score()const{
   I ans=0;
   for(int a=0;a<=4;a++)for(int b=a?-4:1;b<=4;b++){
     I v=weight[max(a,abs(b))][min(a,abs(b))];
     if(v)ans+=4*v*dist(a,b);
   }
   return ans;
 }
};
void test(){
 mt19937 rng(101);
 for(int trial=0;trial<500;trial++){
   Grid g;
   U q[2]={};I z=cap;
   for(int i=0;i<N;i++){
     int p=cell(i),x=trial==0?0:trial==1?1:rng()%2;
     g.set(p,x);
     for(int t=0;t<2;t++){
       int j=t?p/13:p%13;
       for(int b=max(0,j-2);b<=min(j,10);b++){
         U v=T[i][t][b].v[(q[t]>>off(t,b))&mask(t,b)];
         z-=uint32_t(v>>(32*x));
       }
       q[t]=(q[t]&~bit(t,p))|(x?bit(t,p):0);
     }
   }
   assert(g.score()==z+58*W);
 }
 cout<<"Grid cross-checks passed"<<endl;
}
// Compare the words read on the images of (1,2), (2,3), ..., (5,6).
// q=0 is the identity, q=1 transpose. q=2,3 are known after 78
// pixels and q=4,5 after 103. The two remaining images need no test.
constexpr int keyIndex(int q,int i){
 switch(q){
   case 0: return place(i,i+1);
   case 1: return place(i+1,i);
   case 2: return place(i,11-i);
   case 3: return place(11-i,i);
   case 4: return place(12-i,i+1);
   default:return place(i+1,12-i);
 }
}
template<int q,int i=1> inline unsigned word(U low,U high){
 if constexpr(i>5)return 0;
 else{
   constexpr int k=keyIndex(q,i);
   static_assert(0<=k&&k<(q<4?78:103));
   unsigned x=((k<64?low:high)>>(k%64))&1;
   return (x<<(5-i))|word<q,i+1>(low,high);
 }
}
bool preferTranspose(U low){
 // Only called for tied words. The first 28 cells are closed under transpose.
 for(int j=0;j<28;j++){
   int p=cell(j),k=pos[p%13*13+p/13];
   if(((low>>k)^(low>>j))&1)return (low>>j)&1;
 }
 return false;
}
int sites[N];
constexpr int split=33;
struct Job{U v,h,path;int lim;};
vector<Job> jobs;
void start(int i,U v,U h,U path,int rem){
 if(i==split){
  // Partial comparison with transpose. All three pairs are known.
  for(int j=1;j<=3;j++){
    int a=keyIndex(0,j),b=keyIndex(1,j);
    assert(a<split&&b<split);
    if(((path>>a)^(path>>b))&1){
      if((path>>a)&1)return;
      break;
    }
  }
  jobs.push_back({v,h,path,rem});return;
 }
 U f=0;int p=cell(i);
 for(int t=0;t<2;t++){
   int j=t?p/13:p%13;
   for(int b=max(0,j-2);b<=min(j,10);b++)
    f+=T[i][t][b].v[((t?h:v)>>off(t,b))&mask(t,b)];
 }
 for(int x=0;x<2;x++){
   int z=rem-int(uint32_t(f>>(32*x)));
   if(z>=0)start(i+1,(v&~bit(0,p))|(x?bit(0,p):0),(h&~bit(1,p))|(x?bit(1,p):0),path|(U(x)<<i),z);
 }
}
struct Worker{
 U nodes=0,leaves=0;
 U path0,path1;
 void leaf(U path,int left){
  leaves++;
  Grid g;
  for(int j=0;j<N;j++){
    U u=j<64?path0:j<128?path1:path;
    g.set(sites[j],(u>>(j%64))&1);
  }
  if((leaves&65535)==1)assert(g.score()==58*W+left);
  if(g.dist(1,0)<58||g.dist(0,1)<58)return;
  for(int a=0;a<=4;a++)for(int b=a?a-4:1;b<=4-a;b++)if(g.dist(a,b)<58)return;
  for(int a=0;a<13;a++)for(int b=a?-12:1;b<=12;b++)if(g.dist(a,b)<58)return;
  cerr<<"Found distance at least 58, budget left "<<left<<endl;
  for(int j=0;j<N;j++)cout<<g.get(j)<<(j%13==12?"\n":"");
  throw g;
 }
 template<int i,int t,int b>
 static inline U fetch(U key){
   if constexpr(b<0||b>10)return 0;
   else return T[i][t][b].v[(key>>off(t,b))&mask(t,b)];
 }
 template<int i> __attribute__((noinline)) void dfs(U v,U h,U path,int rem){
   nodes++;
   if constexpr(i==78){
    auto w=word<0>(path0,path),t=word<1>(path0,path);
    if(w>t||w>word<2>(path0,path)||w>word<3>(path0,path))return;
    if(w==t&&preferTranspose(path0))return;
   }
   if constexpr(i==103){
     auto w=word<0>(path0,path);
     if(w>word<4>(path0,path)||w>word<5>(path0,path))return;
   }
   constexpr int p=cell(i),r=p/13,c=p%13;
   U f=fetch<i,0,c-2>(v)+fetch<i,0,c-1>(v)+fetch<i,0,c>(v)
      +fetch<i,1,r-2>(h)+fetch<i,1,r-1>(h)+fetch<i,1,r>(h);
   if constexpr(i==64){path0=path;path=0;}
   if constexpr(i==128){path1=path;path=0;}
   int a=rem-int(uint32_t(f)),b=rem-int(f>>32);
   if constexpr(i+1<N){
    if(a>=0)dfs<i+1>(v&~bit(0,p),h&~bit(1,p),path,a);
    if(b>=0)dfs<i+1>(v|bit(0,p),h|bit(1,p),path|(U(1)<<(i%64)),b);
   }else{
    if(a>=0)leaf(path,a);
    if(b>=0)leaf(path|(U(1)<<(i%64)),b);
   }
 }
};
int main(int argc,char**argv){
 assert(argc>=2);
 for(int j=0;j<N;j++)sites[j]=cell(j);
 ifstream in(argv[1]);build(in);test();
 start(0,0,0,0,int(cap));
 cout<<"jobs "<<jobs.size()<<endl;
 // Deterministic job numbering.
 sort(jobs.begin(),jobs.end(),[](const Job& a,const Job& b){
   if(a.lim!=b.lim)return a.lim>b.lim;
   return a.path<b.path;
 });
 int selected=argc>2?stoi(argv[2]):-1;
 assert(selected>=-1&&selected<int(jobs.size()));
 for(int g=0;g<256;g++)for(int i=g;i<int(jobs.size());i+=256){
   if(selected>=0&&i!=selected)continue;
   auto [v,h,p,r]=jobs[i];Worker w;
   try { w.dfs<split>(v,h,p,r); }
   catch(const Grid& result) {
     cerr<<"Job "<<i<<", nodes "<<w.nodes<<", weighted leaves "<<w.leaves<<endl;
     return 0;
   }
 }
 cerr<<"No grid in the selected search"<<endl;
 return 1;
}
