// Enumerate maximal pattern-free graphs. The optional second input caps nodes.
#include <iostream>
#include <algorithm>
#include <vector>
#include <cstdlib>
#include <cstdint>
using namespace std;
using Set=__uint128_t;
Set bit(int i){return Set(1)<<i;}
int sizeOf(Set x){return __builtin_popcountll(x)+__builtin_popcountll(x>>64);}
int first(Set x){return (uint64_t)x?__builtin_ctzll(x):64+__builtin_ctzll(x>>64);}
int n,N,idx[18][18],best;
long long nodes,limit;
vector<Set> support[128];
Set all;
int edges[5][2]={{0,4},{1,2},{3,8},{5,6},{7,9}};
void generate(){
 for(int s=0;s<(1<<n);s++)if(__builtin_popcount(s)==10){
  vector<int> u;
  for(int i=0;i<n;i++)if(s>>i&1)u.push_back(i);
  for(int r=0;r<10;r++){
   Set c=0;
   for(auto &e:edges)c|=bit(idx[u[(r+e[0])%10]][u[(r+e[1])%10]]);
   for(Set x=c;x;x&=x-1){int i=first(x);support[i].push_back(c^bit(i));}
  }
 }
}
void dfs(Set p, Set m){
 if(++nodes>limit){cout<<"incomplete, node limit\n";exit(2);}
 int split=-1;
 while(true){
  if(sizeOf(p)>=best)return;
  Set old=p|m; int least=1000000;
  for(Set x=all&~p;x;x&=x-1){
   int i=first(x); Set b=bit(i),common=all; int num=0;
   for(Set a:support[i])if(!(a&m)){
    ++num; common&=a;
    if(!(a&~p)){m|=b;common=0;break;}
   }
   if(!num){if(b&m)return;p|=b;}
   else if(b&m)p|=common;
   else if(num<least){least=num;split=i;}
  }
  if(old==(p|m))break;
 }
 if((p|m)==all){
  for(int i=0;i<N;i++)if(p&bit(i))for(Set a:support[i])if(!(a&~p))return;
  best=sizeOf(p); cout<<"upper "<<best<<" at "<<nodes<<" missing";
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(m&bit(idx[i][j]))cout<<" "<<i<<","<<j;
  cout<<endl;return;
 }
 dfs(p,m|bit(split)); dfs(p|bit(split),m);
}
int main(int argc,char**argv){
 if(argc!=3)return 1;
 n=atoi(argv[1]); if(n<10||n>16)return 1;
 limit=atoll(argv[2]);
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)idx[i][j]=idx[j][i]=N++;
 all=bit(N)-1;best=N+1;generate();
 // Enumerate the edges at distance 3 up to rotations.
 Set ring=0;
 for(int i=0;i<n;i++)ring|=bit(idx[i][(i+3)%n]);
 for(int u=0;u<(1<<n);u++){
  int v=u;bool ok=true;Set p=0;
  for(int i=0;i<n;i++){
   if(v<u)ok=false;
   if(v&1)p|=bit(idx[i][(i+3)%n]);
   v=(v>>1)|((v&1)<<(n-1));
  }
  if(ok)dfs(p,ring^p);
 }
 cout<<"n "<<n<<" optimum "<<best<<" nodes "<<nodes<<endl;
}
