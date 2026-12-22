#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
int n,all,adj[16],out[16],witness[1<<16],blocks[16],countProper;
vector<int> opt[4];
int first(int mask){return __builtin_ctz((unsigned)mask);}
bool independent(int set){
 while(set){
  int v=first(set);
  set^=1<<v;
  if(adj[v]&set)return false;
 }
 return true;
}
// Generate every partition into independent sets. Remove the whole block
// containing the lowest remaining vertex at each recursive step.
vector<int> avail[1<<16];
void partition_blocks(int left,int c,int can,int singletons){
 if(!left){
  countProper++;
  opt[0][can]=min(opt[0][can],c);
  opt[1][can|singletons]=min(opt[1][can|singletons],c);
  if((singletons&blocks[0])==blocks[0])opt[2][can]=min(opt[2][can],c);
  return;
 }
 for(int b:avail[left])
  partition_blocks(left^b,c+1,can|witness[b],singletons|((b&(b-1))?0:b));
}
int main(){
 for(int m=1;m<=9;m++)for(int k=1;m*k<=9;k++){
  n=1+m*k;all=(1<<n)-1;
  fill(adj,adj+n,0);
  vector<pair<int,int>> edges;
  for(int arm=0;arm<m;arm++){
   int a=0;
   for(int d=1;d<=k;d++){
    int b=arm*k+d;
    adj[a]|=1<<b;adj[b]|=1<<a;edges.push_back({a,b});a=b;
   }
  }
  for(int s=1;s<=all;s++){
   avail[s].clear();
   int v=first(s),free=s&~adj[v]&~(1<<v);
   for(int t=free;;t=(t-1)&free){
    if(independent(t))avail[s].push_back(t|(1<<v));
    if(!t)break;
   }
  }
  int hist[3][16]{},multiple=-1,pc=0;
  for(int z=0;z<(1<<(n-1));z++){
   fill(out,out+n,0);
   int sinks=all,sources=all,i=0;
   for(auto [a,b]:edges){
    if(!(z>>i++&1))swap(a,b);
    out[a]|=1<<b;sinks&=~(1<<a);sources&=~(1<<b);
   }
   assert(sinks && sources);
   blocks[0]=sinks;
   // witness[b] lists all vertices having arcs to every member of b
   fill(witness,witness+all+1,0);
   for(int j=0;j<n;j++)for(int b=out[j];b;b=(b-1)&out[j])witness[b]|=1<<j;
   for(auto &v:opt)v.assign(all+1,n+1);
   countProper=0;
   partition_blocks(all,0,0,0);
   if(z==0)pc=countProper;
   assert(pc==countProper);
   int T=all^sinks;
   assert(opt[0][all]==n+1);
   int a=opt[0][T],b=opt[1][all],c=opt[2][T];
   assert(a<=c && b<=c && c<=n && min(a,b)>=2);
   hist[0][a]++;hist[1][b]++;hist[2][c]++;
   if(multiple<0 && (sources&(sources-1)) && (sinks&(sinks-1)) && a==n-max(0,m-2))multiple=z;
   if(!(sources&(sources-1)))assert(a==n-__builtin_popcount(sinks)+1);
   if(!(sinks&(sinks-1)))assert(a==n-__builtin_popcount(sources)+1);
   if(m==3&&k==2&&z==11)assert(a==6);
  }
  cout<<m<<" "<<k<<" "<<pc;
  for(auto& x:hist){
   cout<<" |";for(int j=1;j<=n;j++)if(x[j])cout<<" "<<j<<"="<<x[j];
  }
  cout<<" | "<<multiple<<"\n";
  int r=k%4,h=m*(k/4)+(r==3?m:r>0);
  int low=h+2-(k==1||(m==1&&(k==2||k==5))),high=n-max(0,m-2);
  assert(hist[0][low]&&hist[0][high]);
  for(int j=0;j<=n;j++)if(j<low||j>high)assert(!hist[0][j]);
 }
}
