// Referee: plain exhaustive DFS over all binary words starting with 0. No structural assumption.
// usage: brute k [list]
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <string>
typedef uint64_t u64; typedef unsigned __int128 u128;
static int k,mx,listing; static u64 nodes,nmax;
static u128 W[512]; static int w[512]; static int cnt[512][16];
static std::vector<std::string> best;
static void rec(int len){ // letters w[0..len-1] valid; W[len] = packed last 128 letters
  nodes++;
  if(len>=mx){ if(len>mx){mx=len;nmax=0;best.clear();} nmax++; if(listing){std::string s;for(int i=0;i<len;i++)s+=char('0'+w[i]);best.push_back(s);} }
  for(int c=0;c<2;c++){
    int L=len+1; w[len]=c; W[L]=(W[len]<<1)|(unsigned)c;
    bool bad=false;
    for(int p=1;p<16;p++){ cnt[L][p]= (len>=p && w[len-p]==c)? cnt[len][p]+1:0; if(cnt[L][p]>=(k-1)*p) bad=true; }
    if(bad) continue;
    if(L/k>=16){puts("period range");exit(1);}
    for(int b=3;5*b<=L&&!bad;b++){
      u128 M=(((u128)1)<<b)-1; u128 B[5]; for(int j=0;j<5;j++)B[j]=W[L-j*b]&M;
      bool eq=false; for(int i=0;i<5&&!eq;i++)for(int j=i+1;j<5;j++)if(B[i]==B[j]){eq=true;break;}
      if(!eq)bad=true;
    }
    if(!bad)rec(L);
  }
}
int main(int c,char**v){k=atoi(v[1]);listing=c>2; w[0]=0;W[1]=0;memset(cnt,0,sizeof cnt); mx=0; rec(1);
 printf("k=%d N(k,5)=%d longest=%d count(with complement)=%llu nodes=%llu\n",k,mx+1,mx,(unsigned long long)2*nmax,(unsigned long long)nodes);
 if(listing)for(auto&s:best)puts(s.c_str());}
