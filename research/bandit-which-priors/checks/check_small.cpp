// Written separately from check_rule.py. No arguments. Exact integers. Every history is walked explicitly: for each set K of good arms the
// probability of the history given K is carried along. (1) all weights in {0,1,2}^6 on the six proper sets: if (M) holds, the rule is optimal
// for every listed law pair, n <= NM, every k. (2) W>0 and (M) fails: from W itself, how many fail for n<=NM. For (2) the counts are compared with recorded ones.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
typedef __int128 I; using std::vector;
#define CHECK(c) do{ if(!(c)){ printf("FAILED %s line %d\n",#c,__LINE__); exit(1);} }while(0)
struct G{int a,b,D,n,k; I W[8];
 I like[9][8];
 // best (or rule) value after depth plays with wins s
 I go(int d,int s,bool rule){ if(d==n){I t=0; if(s>=k) for(int K=0;K<8;K++)t+=like[d][K]; return t;}
  I p[3]={0,0,0},mx=0; for(int i=0;i<3;i++){for(int K=0;K<8;K++)if(K&(1<<i))p[i]+=like[d][K]; mx=std::max(mx,p[i]);}
  bool any=false; I r=0;
  for(int i=0;i<3;i++){ if(rule&&p[i]!=mx)continue; I v=0;
   for(int win=0;win<2;win++){ for(int K=0;K<8;K++){int q=(K>>i&1)?a:b; like[d+1][K]=like[d][K]*(win?q:D-q);} v+=go(d+1,s+win,rule);}
   if(!any)r=v; else r=rule?std::min(r,v):std::max(r,v); any=true;}
  return r;}
 I val(bool rule){for(int K=0;K<8;K++)like[0][K]=W[K]; return go(0,0,rule);} };
int main(int c,char**){ if(c!=1){fputs("usage: check_small (no arguments)\n",stderr);return 64;} const int NM=5; int laws[][3]={{1,0,1},{1,0,2},{2,1,2},{2,1,3},{3,1,4},{9,1,10}};
 long good=0,bad=0,badfail=0,tested=0,notP=0;
 for(int code=0;code<729;code++){ int q=code,w[8]={1,0,0,0,0,0,0,1}; for(int K=1;K<7;K++){w[K]=q%3;q/=3;}
  int A[3]={w[1]*w[6],w[2]*w[5],w[4]*w[3]}; int mn=std::min({A[0],A[1],A[2]}); int at=(A[0]==mn)+(A[1]==mn)+(A[2]==mn); bool pos=true; for(int K=1;K<7;K++)pos&=w[K]>0;
  bool M=at>=2, fails=false; if(M){good++; notP+=at==2;} else if(pos)bad++; else continue;
  for(auto&L:laws)for(int n=1;n<=NM;n++)for(int k=1;k<=n;k++){ G g; g.a=L[0];g.b=L[1];g.D=L[2];g.n=n;g.k=k; for(int K=0;K<8;K++)g.W[K]=w[K];
   I x=g.val(false),y=g.val(true); CHECK(x>=y); tested++; if(M)CHECK(x==y); else if(x>y)fails=true; }
  if(!M&&fails)badfail++; }
 printf("(M) holds: %ld priors (%ld not of type (P)), rule optimal in all; n<=%d\n",good,notP,NM);
 printf("W>0 and (M) fails: %ld priors, the rule started from W fails within n<=%d for %ld of them\n",bad,NM,badfail);
 printf("games %ld\n",tested); CHECK(good==456&&notP==321&&bad==33&&badfail==3&&tested==(456+33)*6*15); puts("pass"); }
