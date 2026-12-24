/* The AI referee's search: the greatest number of types over all binary words of length 1..N (first bit 0). */
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
int main(int c,char**v){int N=atoi(v[1]);for(int n=1;n<=N;n++){int best=-1;
 for(unsigned w=0;w<(1u<<(n-1));w++){int S[40];S[0]=0;for(int i=0;i<n;i++)S[i+1]=S[i]+((w>>i)&1);
  int cnt=0;for(int h=1;2*h<=n;h++){unsigned m=0;for(int i=0;i+2*h<=n;i++)if(2*S[i+h]==S[i]+S[i+2*h])m|=1u<<((S[i+2*h]-S[i])/2);cnt+=__builtin_popcount(m);}
  if(cnt>best)best=cnt;}
 printf("%d %d\n",n,best);fflush(stdout);}}
