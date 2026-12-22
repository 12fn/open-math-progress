#include <algorithm>
#include <iostream>
#include <vector>
#include <string>
#include <utility>
#include <cassert>
using namespace std;
using M=__uint128_t;
M bit[18][18],answer;vector<M> red,blue;
int k,N,f[18][18],v[18]; long long nodes=0;
void copies(int i,M m){
 if(i==k){blue.push_back(m);return;}
 for(v[i]=(i?v[i-1]+1:0);v[i]<=N-k+i;v[i]++){
 M y=m;for(int j=0;j<i;j++)if(f[j][i])y|=bit[v[j]][v[i]];
 copies(i+1,y);}
}
bool solve(M r,M b){
 if(++nodes>3000)return false;
 M t=0;
 while(true){
 M old=r|b;
 int best=100;
 for(M clause:blue)if(!(clause&b)){
 M u=clause&~r;if(!u)return false;
 if(!(u&(u-1)))b|=u;
 else{int c=__builtin_popcountll(u)+__builtin_popcountll(u>>64);if(c<best)best=c,t=u;}
 }
 for(M clause:red)if(!(clause&r)){
 M u=clause&~b;if(!u)return false;
 if(!(u&(u-1)))r|=u;
 }
 if(old==(r|b)){
 if(best==100){
 answer=b;
 return true;
 }
 break;}
 }
 M q=t&-t;return solve(r,b|q)||solve(r|q,b);
}
using E = pair<int,int>;
using G = vector<E>;
vector<G> targets;
void enumerate(int s,int r,G &choice,int start,G &g){
 if(g.size()==k-1){
  int seen=1;
  for(int t=1;t<k;t++)
    for(auto [x,y]:g)if(seen&(1<<x|1<<y))seen|=1<<x|1<<y;
  if(seen+1!=(1<<k))return;
  if(r==s+1&&all_of(g.begin(),g.end(),[&](E e){return e.first==s||e.second==r;}))return;
  targets.push_back(g);
  return;
 }
 for(int i=start;i<choice.size();i++){
  g.push_back(choice[i]);enumerate(s,r,choice,i+1,g);g.pop_back();
 }
}
int nbr[18],prevs[10],pos[10];
bool fits(int i=0,int start=0){
 if(i==k)return true;
 int opts=((1<<(k+i))-1)&~((1<<start)-1);
 for(int p=prevs[i];p;p&=p-1)opts&=nbr[pos[__builtin_ctz(p)]];
 for(;opts;opts&=opts-1){
  pos[i]=__builtin_ctz(opts);
  if(fits(i+1,pos[i]+1))return true;
 }
 return false;
}
void filter(M b){
 for(int i=0;i<N;i++){
  nbr[i]=0;for(int j=i+1;j<N;j++)if(!(bit[i][j]&b))nbr[i]|=1<<j;
 }
 int cnt=0;
 for(auto &g:targets){
  fill(prevs,prevs+k,0);
  for(auto [x,y]:g)prevs[y]|=1<<x;
  if(fits())targets[cnt++]=g;
 }
 if(cnt==targets.size())return;
 for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)cout<<int(bool(b&bit[i][j]));
 cout<<"\n";targets.resize(cnt);
}
int main(int argc,char**argv){
 k=atoi(argv[1]);N=2*k-1;int j=0;
 for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)bit[a][b]=bit[b][a]=(M)1<<j++;
 for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++)red.push_back(bit[a][b]|bit[b][c]|bit[a][c]);
 for(int s=1;s<k-2;s++)for(int r=s+1;r<k-1;r++){
  G g={{0,r},{s,k-1}},choice;
  for(int i=0;i<k;i++)for(int j=i+1;j<k;j++){
   if(i==0&&j<=r||j==k-1&&i>=s||i==0&&j==k-1)continue;
   choice.emplace_back(i,j);
  }
  enumerate(s,r,choice,0,g);
 }
 cerr<<k<<" targets "<<targets.size()<<"\n";
 for(int a=1;a<=k-2;a++)for(int b=1;b<=k-2;b++){
  string s="01234";int v[]={1,a,k-1-a,k-1-b,b};
  do{
   string w="";for(char x:s)w+=string(v[x-48],x);
   M col=0;for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)
     if(abs(w[i]-w[j])==2||abs(w[i]-w[j])==3)col|=bit[i][j];
   filter(col);
  }while(next_permutation(s.begin(),s.end()));
 }
 cerr<<"after C5 "<<targets.size()<<"\n";
 for(int idx=0;idx<targets.size();){
  for(auto [x,y]:targets[idx])f[x][y]=1;
  blue.clear();copies(0,0);nodes=0;
  for(auto [x,y]:targets[idx])f[x][y]=0;
  if(!solve(0,0)){idx++;continue;}
  filter(answer);
  M rev=0;for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)if(answer&bit[i][j])rev|=bit[N-1-j][N-1-i];
  filter(rev);idx=0;
 }
 cerr<<"left "<<targets.size()<<"\n";
 for(auto &g:targets){for(auto [x,y]:g)cerr<<x+1<<y+1<<" ";cerr<<"\n";}
}
