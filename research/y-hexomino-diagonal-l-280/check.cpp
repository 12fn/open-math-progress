// Independent replay of a negative certificate. Compile as C++17 or later.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
#include <array>
#include <cassert>
#include <string>
#include <cstdlib>
using namespace std;
using Mask=__uint128_t;
struct Cell{int x,y;};
struct Entry{Mask key;int index;};
struct Verify {
 int w,n,goal;
 vector<Cell> region;
 vector<vector<Mask>> moves;
 vector<Entry> failed;
 long long splits=0;
 bool visit(int i,Mask covered){
   while(covered&1){i++;covered>>=1;}
   if(i>=goal)return true;
   uint64_t a=covered, b=covered>>64;
   uint64_t h=(a^b*11995408973635179863ULL^i*337120223ULL)*11400714819323198485ULL;
   auto &slot=failed[(h^(h>>33))&(failed.size()-1)];
   if(slot.index==i+1&&slot.key==covered)return false;
   ++splits;
   for(Mask m:moves[i])if(!(covered&m)&&visit(i,covered|m))return true;
   slot={covered,i+1};
   return false;
 }
 bool test(int width,int side,int method,int bits){
    w=width;n=side;
    vector<vector<int>> ids(n,vector<int>(n,-1));
    if(method==2){
      // Truncated strip. Side is the number of required rows.
      n=max(w,side+4);
      ids.assign(n,vector<int>(n,-1));
      for(int y=0;y<side+4;y++)for(int x=0;x<w;x++)region.push_back({x,y});
      goal=w*side;
    }else{
      for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(x<w||y<w)region.push_back({x,y});
      goal=region.size();
    }
    sort(region.begin(),region.end(),[&](Cell a,Cell b){
       if(method==1)return make_pair(a.y-a.x,a.x)<make_pair(b.y-b.x,b.x);
       if(method==2)return make_pair(a.y,a.x)<make_pair(b.y,b.x);
       return make_pair(-a.y,a.x)<make_pair(-b.y,b.x);
    });
    moves.resize(region.size());
    for(int i=0;i<int(region.size());i++)ids[region[i].x][region[i].y]=i;
    for(Cell c:region)for(Cell v:vector<Cell>{{1,0},{-1,0},{0,1},{0,-1}})for(int turn:{1,-1}){
       // Anchor at the degree-3 vertex. v points along the three-cell arm.
       int first=region.size(),last=-1;
       vector<int> indices;
       for(Cell offset:vector<Cell>{{0,0},{v.x,v.y},{2*v.x,2*v.y},{3*v.x,3*v.y},
                                      {-v.x,-v.y},{turn*v.y,-turn*v.x}}){
          int x=c.x+offset.x,y=c.y+offset.y;
          if(x<0||y<0||x>=n||y>=n||ids[x][y]<0)break;
          int j=ids[x][y];
          indices.push_back(j);
          first=min(j,first); last=max(j,last);
       }
       if(indices.size()==6){
          if(last-first>=128){cerr<<"mask overflow\n";exit(2);}
          Mask m=0;
          for(int j:indices)m|=Mask(1)<<(j-first);
          moves[first].push_back(m);
       }
    }
    failed.resize(1ULL<<bits);
    return visit(0,0);
 }
};
int main(int argc,char**argv){
 if(argc!=5)return 2;
 Verify v;
 int w=atoi(argv[1]),side=atoi(argv[2]),method=atoi(argv[3]),bits=atoi(argv[4]);
 if(w<1||w>40||side<1||side>64||method<0||method>2||bits<1||bits>26)return 2;
 bool ok=v.test(w,side,method,bits);
 cout<<v.splits<<" "<<(ok?"YES":"NO")<<endl;
}
