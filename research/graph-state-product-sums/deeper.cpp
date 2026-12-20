// Find paths of successive controlled phase flips in local bases (search only).
#include <iostream>
#include <sstream>
#include <algorithm>
#include <array>
#include <string>
#include <unordered_map>
#include <cassert>
using namespace std;
constexpr int N=9,K=1<<N;
using State=array<int,N>;
int ip(int x,int y){return __builtin_parity(((x>>N)&y)^((y>>N)&x));}
struct Orbit{
 int count[K]={},op[K]={},lower=1;
 unsigned long long key=0;
 Orbit(const State &s){
  for(int j=0;j<N;j++)for(int k=0;k<(1<<j);k++){
    int w=op[k+(1<<j)]=op[k]^s[j];
    count[(w|(w>>N))&(K-1)]++;
  }
  count[0]++;
  for(int j=0;j<N;j++)for(int k=0;k<K;k++)if(k>>j&1)count[k]+=count[k^(1<<j)];
  // Hash of vertex invariants is just for pruning. No completeness assumption.
  unsigned long long h[N]={};
  for(int k=1;k<K;k++){
    int j=__builtin_popcount(k);
    int d=(1<<j)/count[k];
    lower=max(lower,d);
    if(j>4)continue;
    unsigned long long v=1009*j+d;
    v=(v^(v>>1))*91823257ULL;v^=v<<23;v*=v;
    for(int t=k;t;t&=t-1)h[__builtin_ctz(t)]+=v;
  }
  sort(h,h+N);
  for(auto x:h)key=(key^x)*1000000007ULL;
 }
};
struct Basis {
 int rank=0,row[N]={},mask[N]={};
 string name;
 void add(int a,int b){
  while(a){
   int j=__builtin_ctz(a);
   if(row[j])a^=row[j],b^=mask[j];
   else{row[j]=a;mask[j]=b;rank++;return;}
  }
 }
};
unordered_map<unsigned long long,int> bad;
long long calls;
bool solve(const State&s,int budget,string &out);
bool findbasis(const State&s,int budget,string&out,const Basis &b,int i,int target,bool move){
 if(b.rank>target || (move && N-i+b.rank<target))return false;
 if(i==N){
  if(!move){out=b.name;return true;}
  int d=1<<target;
  int v[K]={},r=1;
  for(int j=0;j<N;j++)if(b.row[j]){
    for(int k=0;k<r;k++)v[k+r]=v[k]^b.mask[j];
    r*=2;
  }
  for(int k=1;k<d;k++)for(int l=1;l<k;l++)if((k^l)>k){
   int a=v[k],c=v[l];
   State next;
   for(int j=0;j<N;j++)next[j]=s[j]^(ip(s[j],a)?c:0)^(ip(s[j],c)?a:0);
   if(solve(next,budget-d/4,out)){
    out=b.name+" "+to_string((a|(a>>N))%K)+" "+to_string((c|(c>>N))%K)+" "+out;
    return true;
   }
  }
  return false;
 }
 for(char p:{'Z','X','Y'}){
  int v=((p!='Z')<<(i))|((p!='X')<<(i+N));
  int u=0;
  for(int j=0;j<N;j++)u|=ip(s[j],v)<<j;
  Basis t=b;
  t.add(u,v);t.name+=p;
  if(findbasis(s,budget,out,t,i+1,target,move))return true;
 }
 return false;
}
bool solve(const State&s,int budget,string &out){
 if(budget<1)return false;
 ++calls;
 Orbit orb(s);
 if(orb.lower>budget)return false;
 auto it=bad.find(orb.key);
 if(it!=bad.end()&&it->second>=budget)return false;
 int start=31-__builtin_clz(budget);
 if(findbasis(s,budget,out,Basis(),0,start,false))return true;
 for(int k=start+1;k<=6 && (1<<k)/4<budget;k++)
  if(findbasis(s,budget,out,Basis(),0,k,true))return true;
 bad[orb.key]=max(bad[orb.key],budget);
 return false;
}
int main(int argc,char**argv){
 int limit=argc>1?atoi(argv[1]):28;
 string line;
 while(getline(cin,line)){
  int id,n;string es,e;istringstream in(line);
  in>>id>>n>>es;
  if(n!=N)continue;
  State s;
  for(int i=0;i<N;i++)s[i]=1<<i;
  while(in>>e){
   int i=e[0]-'0',j=e[1]-'0';s[i]|=1<<(N+j);s[j]|=1<<(N+i);
  }
  string out;
  cout<<id<<" "<<(solve(s,limit,out)?out:"-")<<endl;
  cerr<<id<<": "<<calls<<" calls, "<<bad.size()<<" pruned keys"<<endl;
 }
}
