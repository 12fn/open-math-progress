// exact N(k,r): DFS over binary words (first letter 0), check only factors ending at last letter
#include <bits/stdc++.h>
using namespace std; int K,R; char w[4000]; long long nodes=0,lim; int best=0; string bw;
bool eq(int a,int b,int l){return memcmp(w+a,w+b,l)==0;}
bool bad(int n){
 for(int d=1;d*K<=n;d++){ if(eq(n-d*K,n-d*K+d,d*(K-1))) return true;}
 for(int b=1;b*R<=n;b++){ bool dis=true; int s=n-b*R;
  for(int i=R-1;i>=0&&dis;i--)for(int j=i-1;j>=0;j--) if(eq(s+i*b,s+j*b,b)){dis=false;break;}
  if(dis) return true;}
 return false;}
int main(int c,char**v){K=atoi(v[1]);R=atoi(v[2]);lim=c>3?atoll(v[3]):(long long)4e18;
 int n=1;w[0]=0;best=1; bool done=false;
 while(true){ if(++nodes>lim)break;
  if(!bad(n)){ if(n>best){best=n;bw.assign(n,'0');for(int i=0;i<n;i++)bw[i]+=w[i];} w[n++]=0; if(n>3900)break; continue;}
  while(n>1&&w[n-1]==1)n--; if(n==1){done=true;break;} w[n-1]=1; }
 printf("k=%d r=%d %s N%s%d nodes=%lld\n",K,R,done?"EXACT":"PARTIAL",done?"=":">=",best+1,nodes);
}
