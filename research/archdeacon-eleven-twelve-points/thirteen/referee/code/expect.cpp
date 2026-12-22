// expect truth.txt T a b out : classes of score<=T having a pair of tips that are two smallest deletions, both in A(<=a) u B(=b & even5), at least one in B.
// also reports pass-1 expectation (pair both <=a).
#include "sys.hpp"
int main(int c,char**v){ auto L=load(v[1]); int T=atoi(v[2]),a=atoi(v[3]),b=atoi(v[4]); ofstream o2(string(v[5])+".p2"),o1(string(v[5])+".p1"),o3(string(v[5])+".p2only"); long n1=0,n2=0,n3=0,tot=0; map<int,long>h;
 for(auto&x:L){ int d[13]; if(score(x,d)>T)continue; tot++; int n=x.n; vector<int>s(d,d+n); sort(s.begin(),s.end()); bool p1=s[1]<=a,p2=false; int nlow=0,nB=0; 
  // cls: tip usable as B?
  if(s[1]==b){ for(int i=0;i<n;i++)if(d[i]==b){bool e; score(drop(x,i),nullptr,&e); nB+=e;} for(int i=0;i<n;i++)nlow+=d[i]<=a; if(s[0]<b)p2=s[0]<=a&&nB>=1; else p2=nB>=2; }
  if(p1){n1++;o1<<str(x)<<"\n";} if(p2){n2++;h[score(x)]++;o2<<str(x)<<"\n";} if(p2&&!p1){n3++;} }
 printf("truth<=%d: %ld  pass1 expected %ld  pass2 expected %ld :",T,tot,n1,n2); for(auto&k:h)printf(" %d=%ld",k.first,k.second); puts(""); }
