// Search only. Lists the leg-count vectors, one per relabeling class, and the line-optimal ones.
#include <algorithm>
#include <array>
#include <iostream>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;
using U=unsigned long long;
using Vec=array<int,15>;
struct Day{int pairs,home,city[6]; U arcs;};
Day days[120];
int daycount=0,edge[6][6],order[10];
void init(int mask,Day d){
 if(mask==63){days[daycount++]=d;return;}
 int a=__builtin_ctz(63^mask);
 for(int b=a+1;b<6;b++)if(!(mask>>b&1)){
  for(int h:{a,b}){
   Day e=d;e.home|=1<<h;e.pairs|=1<<edge[a][b];
   e.city[a]=e.city[b]=h;
   e.arcs|=1ULL<<(6*h+(a^b^h));
   init(mask|(1<<a)|(1<<b),e);
  }
 }
}
long long total=0,hit=0;
set<Vec>line;
int deg[6],paircut[6][6];
long long assignments=0;
int linecount(const Vec& v){
 int hits=0;
 // test 7 coefficient patterns up to reversing the line
 for(int a=0;a<6;a++)if(deg[a]==14||deg[a]==16)
 for(int b=0;b<6;b++)if(a!=b){
  int ab=paircut[a][b];
  if(ab!=16&&ab!=18&&ab!=22)continue;
  for(int c=0;c<6;c++)if(c!=a&&c!=b){
   int abc=ab+deg[c]-2*(v[edge[a][c]]+v[edge[b][c]]);
   if(abc!=20&&abc!=22)continue;
   int m=63^(1<<a)^(1<<b)^(1<<c);
   for(int f=0;f<6;f++)if(m>>f&1&&deg[f]==14)
   for(int e=0;e<6;e++)if(e!=f&&m>>e&1){
    int ef=paircut[e][f];
    if(deg[a]==14&&abc==20&&ab==18&&ef==18)hits++;
    if(ab==16&&((ef==18&&deg[a]+abc==36)||(ef==22&&deg[a]+abc==34)))hits+=2;
   }
  }
 }
 return hits;
}

unordered_set<U> pool[61];
int perm[6]={0,1,2,3,4,5};
int names[6];
U canon(Vec v) {
 int s[6]={}; for(int x:v)if(x>8)abort();
 for(int i=0;i<6;i++)for(int j=0;j<6;j++)if(i!=j)s[i]+=1<<(3*v[edge[i][j]]);
 auto cmp=[&](int i,int j){return s[i]>s[j];};
 for(int i=0;i<6;i++)perm[i]=i;
 stable_sort(perm,perm+6,cmp);
 U best=0;
 do{
 U z=0;
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)z=z*16+v[edge[perm[i]][perm[j]]];
 if(z>best){best=z;for(int i=0;i<6;i++)names[perm[i]]=i;}
 // iterate ties
 int k=5;
 while(k>0){
 int a=k;while(a>0&&s[perm[a-1]]==s[perm[k]])--a;
 if(next_permutation(perm+a,perm+k+1))break;
 k=a-1;
 }
 if(k<=0)break;
 }while(true);
 return best;
}
void emit(){
 total++;
 Vec v={};
 int len=0;
 for(int a=0;a<6;a++){
  int c=a;
  for(int r=0;r<=10;r++){
   int y=r==10?a:days[order[r]].city[a];
   if(c!=y){v[edge[c][y]]++;len++;}
   c=y;
  }
 }
 U u=canon(v); pool[len].insert(u);
 for(int a=0;a<6;a++){
  deg[a]=0;
  for(int b=0;b<6;b++)if(b!=a)deg[a]+=v[edge[a][b]];
  for(int b=0;b<a;b++)paircut[a][b]=paircut[b][a]=deg[a]+deg[b]-2*v[edge[a][b]];
 }
 if(u==0x644202044404424ULL){
  static bool printed=false;
  if(!printed){
   for(int i=0;i<6;i++){
    int a=find(names,names+6,i)-names;
    for(int r:order)cerr<<names[days[r].city[a]];
    cerr<<" ";
   }
   cerr<<"\n";printed=true;
  }
 }
 if(int matches=linecount(v)){assignments+=matches;line.insert(v);hit++;}
}
vector<int> nextday[120];
void dfs(int r,U arcs,int forbid,int road){
 if(r==10){emit();return;}
 for(int j:nextday[order[r-1]]){
  auto& d=days[j];
  if((d.arcs&arcs)||(d.home&forbid)||((~d.home)&road))continue;
  order[r]=j;
  int p=d.home&days[order[r-1]].home,q=d.home|days[order[r-1]].home;
  if(r>=2){p&=days[order[r-2]].home;q|=days[order[r-2]].home;}
  else{p=0;q=63;}
  dfs(r+1,arcs|d.arcs,p,q^63);
 }
}
int main(){
 int h=0;
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)edge[i][j]=edge[j][i]=h++;
 init(0,{});
 for(int i=0;i<120;i++)for(int j=0;j<120;j++)if(!(days[i].pairs&days[j].pairs))nextday[i].push_back(j);
 dfs(1,days[0].arcs,0,0);
 cerr<<assignments<<" hits counting both orders, "<<total<<" fixed first day, "<<hit<<" line, unique vectors "<<line.size()<<" line\n";

 for(int k=0;k<=60;k++)if(pool[k].size()){
 cerr<<k<<" "<<pool[k].size()<<endl;
 for(U x:pool[k])cout<<hex<<x<<"\n";
 }
 for(auto v:line)cout<<"L"<<hex<<canon(v)<<"\n";
}
