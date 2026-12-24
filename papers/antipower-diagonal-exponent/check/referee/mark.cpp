// Lemma 7 on ALL binary words of length n, with the measured least period of each mark in place of Lemma 6.
// usage: mark n
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <set>
typedef long long ll;
int main(int c,char**v){int n=atoi(v[1]);ll bad=0,eq=0,cnt=0,sharp=0;char w[64];
 for(unsigned x=0;x<(1u<<(n-1));x++){for(int i=0;i<n;i++)w[i]=(x>>i)&1;
  for(int L=1;L<n;L++)for(int g=1;g<=L+1&&L+g-1<=n;g++){bool S[64]={0};int M=0;
   for(int t=0;t+L<=n;t+=g){M++;int p=1;while(p<L&&memcmp(w+t,w+t+p,L-p))p++;int q=0;
     for(int u=t+1;u+L<=n;u++)if(!memcmp(w+t,w+u,L)){q++;S[u-t]=1;}
     cnt++;if(q*p>n-L-t)bad++;if(q&&q*p==n-L-t)sharp++;}
   if(M!=(n-L)/g+1)bad++;
   for(int r=2;r*(L+g-1)<=n;r++)for(int b=L+g-1;r*b<=n;b++)for(int i=0;i<r;i++)for(int j=i+1;j<r;j++)
     if(!memcmp(w+i*b,w+j*b,b)){eq++;if(!S[(j-i)*b])bad++;}}}
 printf("n=%d marks=%lld equalities=%lld bad=%lld tight=%lld\n",n,cnt,eq,bad,sharp);}
