// Third implementation of the proof.md section 5 charge maximum, from the text.
// Rooted at an external LEAF segment rather than cut at an internal segment, 128-bit arithmetic,
// each half-integral charge ceiled exactly where the text says. Prints h, max over q>=2.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
using namespace std; typedef __int128 I; typedef long long ll;
static I ce(I a,I b){ return a/b+(a%b!=0); }
int main(int c,char**v){ for(int i=1;i<c;i++){ int h=atoi(v[i]),H=h-1; I n=4*h+2;
 vector<vector<I>> J(H+1,vector<I>(H+1)),S(H+1,vector<I>(H+1,-1));
 for(int t=0;t<=H;t++)for(int k=t?1:0;k<=t;k++){ bool ext=t==k; int l=ext?k:k-1; I s=ce(n*((2*l+1)*(k+2)+2*l),2);
  for(int d=0;d<l;d++){ I a=4*(H-t)+4+2*(2*d+1),b=a+2; s+=ce(a*(n-a)*(l+2),2*(l-d)); s+=ce(b*(n-b)*(l+2-(ext?1:0)),2*(d+1)); } J[t][k]=s; }
 auto w=[](int t,int k)->I{return (k+2)*((k==1&&t>1)?2:1);};
 auto A=[&](int t1,int k1,int t2,int k2,int t3,int k3)->I{ I a=4*t1+2,b=4*t2+2,d=4*t3+2,P=a*b+b*d+a*d,x=w(t1,k1),y=w(t2,k2),z=w(t3,k3);
   return ce(24*P*(1+(I)(k1+1)*(k2+1)*(k3+1))+P*(x+y+z)+3*(a*b*z+b*d*x+a*d*y),36); };
 I best=0;
 for(int s=1;s<H;s++)for(int k=1;k<=H-s;k++){ I m=-1; bool root=k==H-s; // root: parent is an external leaf segment
   for(int u=(s+1)/2;u<=s;u++){int x=s-u; for(int j=1;j<=u;j++)for(int i2=x?1:0;i2<=x;i2++){ if(root&&j==u&&i2==x)continue;
     I q=A(H-s,k,u,j,x,i2)+J[u][j]+J[x][i2]; if(j<u)q+=S[u-j][j]; if(i2<x)q+=S[x-i2][i2]; m=max(m,q);} }
   if(root){ if(m>=0) best=max(best,m+J[k][k]); } else S[s][k]=m; }
 printf("%d %lld\n",h,(ll)best); fflush(stdout);} }
