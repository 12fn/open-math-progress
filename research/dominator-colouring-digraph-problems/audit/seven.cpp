#include "common.h"
// order 7 labelled: m for every graph, subgraph DP over edge deletions + smaller supports, inequality (3)
int main(){ vector<vector<u8>> MT(8); MT[1]={1}; for(int n=2;n<=7;n++){auto P=parts(n);vector<pair<int,int>>E;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)E.push_back({i,j});int m=E.size();MT[n].assign(1<<m,0);vector<u8>BM(1<<m,0);int gap=-9;long cnt=0,b3=0,viol=0,span=0; int dis=-9;
 for(int g=0;g<1<<m;g++){int N[8]={0};for(int i=0;i<m;i++)if(g>>i&1){N[E[i].first]|=1<<E[i].second;N[E[i].second]|=1<<E[i].first;} int M=MT[n][g]=mfast(n,N,P);int s=0;for(int v=0;v<n;v++)if(N[v])s|=1<<v;int r=s&-s,o=0;while(r!=o){o=r;for(int v=0;v<n;v++)if(r>>v&1)r|=N[v];}
  int best=1; if(g&&r==s){int k=__builtin_popcount(s);if(k==n)best=M;else{int lab[8],q=0;for(int v=0;v<n;v++)if(s>>v&1)lab[v]=q++;int id=0,I[64];for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)I[i*k+j]=id++;int y=0;for(int i=0;i<m;i++)if(g>>i&1)y|=1<<I[lab[E[i].first]*k+lab[E[i].second]];best=MT[k][y];}}
  for(int i=0;i<m;i++)if(g>>i&1)best=max<int>(best,BM[g^(1<<i)]);BM[g]=best; if(r==(1<<n)-1){cnt++;int c=chrom(n,N,P);if(M-c>(n-1)/3)b3++;if(best-M>gap)gap=best-M,span=0;if(best-M==gap)span++;}}
 printf("n=%d connected %ld mingap %d want %d hosts %ld viol(3) %ld\n",n,cnt,gap,(n-1)/3,span,b3);fflush(stdout);}
}
