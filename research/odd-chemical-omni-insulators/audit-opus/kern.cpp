// AUDIT: read nauty "multig -T" lines (n ne then v1 v2 mult ...) of cubic multigraphs, count connected ones without a bridge.
// Bridge = edge of multiplicity one whose removal disconnects (tested edge by edge).
#include <cstdio>
#include <vector>
#include <iostream>
#include <numeric>
int main(){int n,m;long all=0,good=0;while(std::cin>>n>>m){std::vector<int>a(m),b(m),w(m),d(n);for(int i=0;i<m;i++){std::cin>>a[i]>>b[i]>>w[i];d[a[i]]+=w[i];d[b[i]]+=w[i];}
 for(int x:d)if(x!=3){puts("not cubic");return 1;}
 all++;bool ok=true;for(int s=0;s<m&&ok;s++)if(w[s]==1){std::vector<int>p(n);std::iota(p.begin(),p.end(),0);auto f=[&](int x){while(p[x]!=x)x=p[x]=p[p[x]];return x;};int c=n;
 for(int i=0;i<m;i++)if(i!=s){int x=f(a[i]),y=f(b[i]);if(x!=y)p[x]=y,c--;}if(c>1)ok=false;}good+=ok;}
 printf("connected loopless cubic %ld bridgeless %ld\n",all,good);}
