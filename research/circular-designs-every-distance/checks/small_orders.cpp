// Exhaustive search: circles of n(n-1) plots on n letters in which each ordered
// pair of different letters occurs exactly once at each distance 1..k.
// Usage: ./small_orders n [k]   (k is 3 if left out). Backtracking, letters in
// order of first appearance. Complete for n = 4 to 8 at k = 3: none exists.
#include <cstdio>
#include <cstdlib>
int K=3,n,L,w[80];bool u[4][9][9];unsigned long long nodes;long long sol;
void go(int i){nodes++;
 if(i==L){ // wrap pairs
  int c=0;struct{int d,a,b;}s[9];bool ok=true;
  for(int d=1;d<=K&&ok;d++)for(int j=L-d;j<L;j++){int a=w[j],b=w[(j+d)%L];if(a==b||u[d][a][b]){ok=false;break;}u[d][a][b]=1;s[c++]={d,a,b};}
  while(c)c--,u[s[c].d][s[c].a][s[c].b]=0; if(ok){sol++;if(sol==1){printf("K=%d example:",K);for(int j=0;j<L;j++)printf(" %d",w[j]);puts("");}} return;}
 int m=0;for(int j=0;j<i&&j<n;j++)if(w[j]>m)m=w[j];
 static int mx[80];mx[i]=i?(mx[i-1]>w[i-1]?mx[i-1]:w[i-1]):-1;
 for(int x=0;x<n&&x<=mx[i]+1;x++){bool ok=true;for(int d=1;d<=K&&d<=i;d++)if(w[i-d]==x||u[d][w[i-d]][x]){ok=false;break;}
  if(!ok)continue;for(int d=1;d<=K&&d<=i;d++)u[d][w[i-d]][x]=1;w[i]=x;go(i+1);for(int d=1;d<=K&&d<=i;d++)u[d][w[i-d]][x]=0;}}
int main(int c,char**v){n=atoi(v[1]);if(c>2)K=atoi(v[2]);L=n*(n-1);go(0);printf("n=%d sequences (letters in order of appearance)=%lld nodes=%llu\n",n,sol,nodes);}
