/* Second checker: reads "N n k" then k triples "l a b"; marks spheres cell by cell; reports failures. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(void){int N,n,k;long tot=0,bad=0;int mxN=0;
 while(scanf("%d %d %d",&N,&n,&k)==3){int D=N+n-2,f=0;char*lu=calloc(D+2,1),*vu=calloc(N*n,1),*c=calloc(N*n,1);
  for(int q=0;q<k;q++){int l,a,b;if(scanf("%d %d %d",&l,&a,&b)!=3)return 2;
   if(l<1||l>D||a<0||a>=n||b<0||b>=N){f=1;continue;}
   if(lu[l]++)f=1; if(vu[a*N+b]++)f=1;
   for(int dx=-l;dx<=l;dx++){int i=a+dx,r=l-abs(dx);if(i<0||i>=n)continue;
     if(b-r>=0)c[i*N+b-r]=1; if(b+r<N)c[i*N+b+r]=1;}}
  for(int z=0;z<N*n;z++)if(!c[z]){f=1;break;}
  tot++;if(N>mxN)mxN=N;if(f){bad++;printf("BAD %d %d\n",N,n);}
  free(lu);free(vu);free(c);}
 printf("checked %ld grids, max N %d, bad %ld\n",tot,mxN,bad);return bad!=0;}
