#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
const U all=(U(1)<<50)-1;
U adj[50];
void edge(int a,int b){ adj[a]|=1UL<<b;adj[b]|=1UL<<a; }
int perm[50],ord[50];
U prevN[50],prevF[50];
int total;
void dfs(int k,U freeSet){
  if(!freeSet){
    for(int x:perm)putchar(x);
    total++;return;
  }
  U y=freeSet;
  for(U p=prevN[k];p;p&=p-1)y&=adj[perm[__builtin_ctzll(p)]];
  if(!y)return;
  // For non-neighbours postponing all tests to the end is safe as permutations preserve edge count
  for(;y;y&=y-1){
    int b=__builtin_ctzll(y);
    if(adj[b]&~freeSet){
        if(__builtin_popcountll(adj[b]&~freeSet)!=__builtin_popcountll(prevN[k]))continue;
    }
    perm[ord[k]]=b;
    dfs(k+1,freeSet^(1UL<<b));
  }
}
int main(){
  for(int i=0;i<25;i++){
    edge(i,i/5*5+(i+1)%5);edge(i+25,25+i/5*5+(i+2)%5);
    for(int m=0;m<5;m++)edge(i,25+m*5+(i%5+25-m*(i/5))%5);
  }
  U used=0;
  for(int k=0;k<50;k++){
    int best=-1,v=-1;
    for(U x=all^used;x;x&=x-1){
      int i=__builtin_ctzll(x),c=__builtin_popcountll(used&adj[i]);
      if(c>best)best=c,v=i;
    }
    ord[k]=v;prevN[k]=used&adj[v];used|=1UL<<v;
  }
  dfs(0,all);fprintf(stderr,"%d permutations\n",total);
}
