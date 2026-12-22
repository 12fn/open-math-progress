// Tries every nonorientable state of each alternating 13-crossing diagram.
// stdin: 13 cyclic quadruples in traversal numbering per knot.
#include <algorithm>
#include <iostream>
#include <numeric>
using namespace std;
int main(){
 int p[13][4];
 while(cin>>p[0][0]){
  for(int i=1;i<52;i++)if(!(cin>>p[i/4][i%4]))return 1;
  int seifert=0;
  for(int i=0;i<13;++i) {
   int a=p[i][0],b=p[i][1],c=p[i][2],d=p[i][3];
   if(a%26+1!=c || (b%26+1!=d && d%26+1!=b))return 2;
   if(b%26+1==d)seifert|=(1<<i);
  }
  int best=100;
  for(int m=0;m<8192;++m)if(m!=seifert){
   int parent[27];iota(parent,parent+27,0);
   auto root=[&](int a){while(a!=parent[a])a=parent[a];return a;};
   int circles=26;
   for(int i=0;i<13;i++) for(int j:{0,2}){
    int a=root(p[i][j]),b=root(p[i][j^((m>>i&1)?3:1)]);
    if(a!=b){parent[a]=b;--circles;}
   }
   best=min(best,14-circles);
  }
  cout<<best<<'\n';
 }
}
