// referee: all permutations, naive triple test for 321 and for 123; hist of width-k descents, k=1..n+1
#include <bits/stdc++.h>
using namespace std;
int main(int c,char**v){int N=atoi(v[1]);
 for(int n=0;n<=N;n++){vector<int>p(n);iota(p.begin(),p.end(),1);
  vector<map<int,long>>H(8),G(8);
  do{ bool a=true,b=true;
   for(int i=0;i<n&&(a||b);i++)for(int j=i+1;j<n&&(a||b);j++)for(int l=j+1;l<n;l++){
     if(p[i]>p[j]&&p[j]>p[l])a=false; if(p[i]<p[j]&&p[j]<p[l])b=false;}
   if(a||b)for(int k=1;k<8;k++){int d=0;for(int i=0;i+k<n;i++)d+=p[i]>p[i+k]; if(a)H[k][d]++; if(b)G[k][d]++;}
  }while(next_permutation(p.begin(),p.end()));
  for(int k=1;k<8;k++){for(int w=0;w<2;w++){auto&M=w?G[k]:H[k];printf("%d %d %d",w?123:321,n,k);int m=M.empty()?0:M.rbegin()->first;for(int d=0;d<=m;d++)printf(" %ld",M.count(d)?M[d]:0L);puts("");}}
 }}
