#include "common.h"
int main(int c,char**a){ int NM=atoi(a[1]); vector<vector<u8>> CT(8),MT(8),conn(8); 
 CT[1]={1};MT[1]={1};
 for(int n=2;n<=NM;n++){ auto P=parts(n); vector<pair<int,int>>E; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)E.push_back({i,j}); int m=E.size(); long T=1;vector<long>p3; for(int i=0;i<m;i++){p3.push_back(T);T*=3;}
  vector<int> ID(n*n); for(int i=0;i<m;i++)ID[E[i].first*n+E[i].second]=i;
  auto&C=CT[n];C.assign(T,0);auto&M=MT[n];M.assign(1<<m,99); vector<u8> B(T,0),BM(1<<m,0),CH(1<<m),IO(1<<m),SUP(1<<m),mh(1<<m,99); vector<char> CN(1<<m),CS(1<<m);
  for(int g=0;g<1<<m;g++){int N[8]={0};for(int i=0;i<m;i++)if(g>>i&1){N[E[i].first]|=1<<E[i].second;N[E[i].second]|=1<<E[i].first;} CH[g]=chrom(n,N,P);IO[g]=iota_(n,N);int s=0;for(int v=0;v<n;v++)if(N[v])s|=1<<v;SUP[g]=s; int r=s&-s,o=0;while(r!=o){o=r;for(int v=0;v<n;v++)if(r>>v&1)r|=N[v];} CS[g]=(r==s);CN[g]=(r==(1<<n)-1);}
  long bad8=0,badh=0,badsrc=0,full=0,fullconn=0,badlim=0,conncount=0; int gapf=-9,gapany=-9; long tight=0; vector<int> d(m);
  for(long t=0;t<T;t++){ long x=t;int g=0,out[8]={0},in[8]={0},N[8]={0}; for(int i=0;i<m;i++){d[i]=x%3;x/=3; if(d[i]){g|=1<<i;int u=E[i].first,v=E[i].second;if(d[i]==2)swap(u,v);out[u]|=1<<v;in[v]|=1<<u;N[u]|=1<<v;N[v]|=1<<u;}}
   int cc=rawc(n,out,P);C[t]=cc;M[g]=min<int>(M[g],cc);
   int mark=0;for(int v=0;v<n;v++)if(__builtin_popcount(out[v])==1)mark|=out[v]; int U=((1<<n)-1)&~mark;bool cl=true;for(int v=0;v<n;v++)if((U>>v&1)&&((U&~(1<<v))&~N[v]))cl=false; if(cl!=(cc==n))bad8++; if(cc==n)full++, fullconn+=CN[g];
   int h=99;for(int S=0;S<1<<n;S++){int k=__builtin_popcount(S);if(k<h){bool ok=true;for(int v=0;v<n;v++)if(out[v]&&!(out[v]&S))ok=false;if(ok)h=k;}} mh[g]=min<int>(mh[g],h); if(!(h<=cc&&cc<=h+CH[g]))badh++; bool src=false;for(int v=0;v<n;v++)src|=!in[v]; if(src&&cc<h+1)badsrc++;
   int best=1; if(CS[g]&&g){ int s=SUP[g]; int k=__builtin_popcount(s); if(k==n)best=cc; else { int lab[8],q=0;for(int v=0;v<n;v++)if(s>>v&1)lab[v]=q++; long y=0; long p[32];p[0]=1;for(int i=1;i<32&&i<k*(k-1)/2+1;i++)p[i]=p[i-1]*3; int id=0; static int IDK[8][64];static bool init[8]; if(!init[k]){init[k]=1;for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)IDK[k][i*k+j]=id++;} for(int i=0;i<m;i++)if(d[i])y+=d[i]*p[IDK[k][lab[E[i].first]*k+lab[E[i].second]]]; best=CT[k][y];}}
   for(int i=0;i<m;i++)if(d[i])best=max<int>(best,B[t-d[i]*p3[i]]); B[t]=best;
   if(CN[g]){conncount++;int q=best-cc;if(q>gapf)gapf=q,tight=0;if(q==gapf)tight++;}
  }
  int gapm=-9,b2=0,b3=0,bK=0,bf=0;long tm=0; for(int g=0;g<1<<m;g++){ int N[8]={0};for(int i=0;i<m;i++)if(g>>i&1){N[E[i].first]|=1<<E[i].second;N[E[i].second]|=1<<E[i].first;}
   if(mfast(n,N,P)!=M[g])bf++; if(mh[g]!=IO[g])b2++; if(!(IO[g]<=M[g]&&M[g]<=IO[g]+CH[g]))b3++; if((M[g]==n)!=(g==(1<<m)-1))bK++;
   int best=1; if(g&&CS[g]){int s=SUP[g],k=__builtin_popcount(s); if(k==n)best=M[g];else{int lab[8],q=0;for(int v=0;v<n;v++)if(s>>v&1)lab[v]=q++; int id=0,I[64];for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)I[i*k+j]=id++; int y=0;for(int i=0;i<m;i++)if(g>>i&1)y|=1<<I[lab[E[i].first]*k+lab[E[i].second]]; best=MT[k][y];}}
   for(int i=0;i<m;i++)if(g>>i&1)best=max<int>(best,BM[g^(1<<i)]);BM[g]=best;
   if(CN[g]){int q=best-M[g];if(q>gapm)gapm=q,tm=0;if(q==gapm)tm++; if(M[g]-CH[g]>(n-1)/3)badlim++;}}
  printf("n=%d orient=%ld conn=%ld c=n:%ld (conn %ld) badP8=%ld badKn=%d badh=%ld badsrc=%ld badiota=%d badm=%d mfastbad=%d | fixedgap=%d(#hosts %ld) want %d | mingap=%d(#%ld) want %d bad(3)=%ld\n",n,T,conncount,full,fullconn,bad8,bK,badh,badsrc,b2,b3,bf,gapf,tight,n-3,gapm,tm,(n-1)/3,badlim);fflush(stdout);
 }
 // all loopless digraphs n<=4(5): criterion with 2-cycles
 for(int n=2;n<=5;n++){auto P=parts(n);vector<pair<int,int>>E;for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j)E.push_back({i,j});long bad=0;for(int g=0;g<1<<E.size();g++){int out[8]={0},N[8]={0};for(size_t i=0;i<E.size();i++)if(g>>i&1){int u=E[i].first,v=E[i].second;out[u]|=1<<v;N[u]|=1<<v;N[v]|=1<<u;}int mark=0;for(int v=0;v<n;v++)if(__builtin_popcount(out[v])==1)mark|=out[v];int U=((1<<n)-1)&~mark;bool cl=true;for(int v=0;v<n;v++)if((U>>v&1)&&((U&~(1<<v))&~N[v]))cl=false;if(cl!=(rawc(n,out,P)==n))bad++;}printf("loopless digraphs n=%d count %d bad %ld\n",n,1<<E.size(),bad);}
}
