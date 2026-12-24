// search.cpp: exhaustive search without a SAT solver. usage: search a b c n
// Is there a set of at most n points in {0..a}x{0..b}x{0..c}, any two within 1 in some coordinate, that meets every level of every coordinate?
// Branching: take a level that is not yet met and has the fewest allowed points; one of these points must be in the set. A point that was tried is forbidden for the later branches.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <bitset>
typedef std::bitset<1331> B;
static int d[3],n,N;static std::vector<int>P[3];static B adj[1331];static std::vector<B>L[3];static unsigned long long nodes=0;static int st[32];
static bool go(int k,const B&cand,int*unmet){ // unmet: bit masks
 nodes++;int need=0;for(int c=0;c<3;c++){int u=__builtin_popcount(unmet[c]);if(u>need)need=u;}
 if(!need){printf("FOUND");for(int i=0;i<k;i++)printf(" (%d,%d,%d)",P[0][st[i]],P[1][st[i]],P[2][st[i]]);puts("");return true;}
 if(k+need>n)return false;
 int best=1<<30;B bb;for(int c=0;c<3;c++)for(int l=0;l<=d[c];l++)if(unmet[c]>>l&1){B s=cand&L[c][l];int z=s.count();if(z<best){best=z;bb=s;}}
 B C=cand;for(int v=bb._Find_first();v<N;v=bb._Find_next(v)){C[v]=0;int u[3]={unmet[0]&~(1<<P[0][v]),unmet[1]&~(1<<P[1][v]),unmet[2]&~(1<<P[2][v])};st[k]=v;if(go(k+1,C&adj[v],u))return true;}
 return false;}
int main(int,char**a){for(int c=0;c<3;c++)d[c]=atoi(a[c+1]);n=atoi(a[4]);for(int x=0;x<=d[0];x++)for(int y=0;y<=d[1];y++)for(int z=0;z<=d[2];z++){P[0].push_back(x);P[1].push_back(y);P[2].push_back(z);}
 N=P[0].size();if(N>1331)return 2;for(int c=0;c<3;c++){L[c].resize(d[c]+1);for(int v=0;v<N;v++)L[c][P[c][v]][v]=1;}
 for(int v=0;v<N;v++)for(int w=0;w<N;w++)for(int c=0;c<3;c++)if(abs(P[c][v]-P[c][w])<=1)adj[v][w]=1;
 B all;for(int v=0;v<N;v++)all[v]=1;int u[3];for(int c=0;c<3;c++)u[c]=(2<<d[c])-1;bool r=go(0,all,u);printf("%d %d %d ; %d : %s, %llu nodes\n",d[0],d[1],d[2],n,r?"exists":"none",nodes);}
