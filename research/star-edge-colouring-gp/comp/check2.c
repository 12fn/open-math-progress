/* Checker 2 (C, independent of check1.py; different algorithm).
   Input (stdin): "k a N0" then lines "n c_0 ... c_{3n-1}" (word W[n]; letter i = colours of
   rim u_i u_{i+1}, spoke u_i v_i, inner v_i v_{i+k}).
   Verifies (C1) every W[n], nmin <= n < N0+a (nmin = 2k+1, or 4 if k = 1), is a star edge colouring of GP(n,k);
            (C2) prefix condition W[n][m] = W[a][m mod a], m < 8k, N0 <= n < N0+a;
            (C3) optionally (argv[1] = NMAX) the glued words W[b] W[a]^x for N0 <= n <= NMAX.
   Star test: at every vertex the three incident edges have distinct colours, and for every pair of
   colours {p,q} every connected component of the subgraph formed by the edges coloured p or q has at
   most 3 edges (union-find).  For a proper colouring that subgraph has max degree 2, so a component
   with >= 4 edges is a path with >= 4 edges or a cycle of length >= 4, i.e. contains a bichromatic
   4-path or is a bichromatic 4-cycle; conversely such a path/cycle lies in one component. */
#include <stdio.h>
#include <stdlib.h>
#define MAXN 4096
static int W[512][3*512]; static int have[512];
static int par[2*MAXN], cnt[2*MAXN];
static int find(int x){ while(par[x]!=x){ par[x]=par[par[x]]; x=par[x]; } return x; }
/* vertices: u_i = i, v_i = n+i. edge 3i: (i, i+1); 3i+1: (i, n+i); 3i+2: (n+i, n+(i+k)%n) */
static int is_star(int n,int k,const int*w){
  if(n<2*k+1) return 0;
  for(int e=0;e<3*n;e++) if(w[e]<0||w[e]>4) return 0;
  for(int i=0;i<n;i++){
    int r=w[3*i], rp=w[3*((i+n-1)%n)], s=w[3*i+1];
    if(r==rp||r==s||rp==s) return 0;                 /* at u_i */
    int c=w[3*i+2], cp=w[3*((i+n-k)%n)+2];
    if(c==cp||c==s||cp==s) return 0;                 /* at v_i */
  }
  for(int p=0;p<5;p++) for(int q=p+1;q<5;q++){
    for(int v=0;v<2*n;v++){ par[v]=v; cnt[v]=0; }
    for(int e=0;e<3*n;e++){
      if(w[e]!=p&&w[e]!=q) continue;
      int i=e/3,t=e%3,x,y;
      if(t==0){x=i;y=(i+1)%n;} else if(t==1){x=i;y=n+i;} else {x=n+i;y=n+(i+k)%n;}
      int a=find(x),b=find(y);
      if(a!=b){ par[a]=b; cnt[b]+=cnt[a]; }
      cnt[find(y)]++;
    }
    for(int v=0;v<2*n;v++) if(find(v)==v && cnt[v]>=4) return 0;
  }
  return 1;
}
int main(int argc,char**argv){
  int k,a,N0,n; int NMAX= argc>1? atoi(argv[1]):0;
  if(scanf("%d %d %d",&k,&a,&N0)!=3) return 2;
  if(!(k>=1&&a>=(k>1?2*k+1:4)&&N0>=8*k&&a<N0&&N0+a<512&&NMAX<MAXN)){ printf("check2: bad parameters\n"); return 1; }
  while(scanf("%d",&n)==1){
    if(n<1||n>=512){ printf("check2: bad n\n"); return 1; }
    for(int j=0;j<3*n;j++) if(scanf("%d",&W[n][j])!=1){ printf("check2: short line\n"); return 1; }
    have[n]=1;
  }
  for(n=(k>1?2*k+1:4);n<N0+a;n++){
    if(!have[n]){ printf("check2: missing n=%d\n",n); return 1; }
    if(!is_star(n,k,W[n])){ printf("check2: W[%d] not a star edge colouring\n",n); return 1; }
  }
  for(n=N0;n<N0+a;n++) for(int m=0;m<8*k;m++) for(int t=0;t<3;t++)
    if(W[n][3*m+t]!=W[a][3*(m%a)+t]){ printf("check2: prefix condition fails n=%d m=%d\n",n,m); return 1; }
  static int g[3*MAXN];
  for(n=N0;n<=NMAX;n++){
    int b=N0+(n-N0)%a;
    for(int j=0;j<3*b;j++) g[j]=W[b][j];
    for(int j=3*b;j<3*n;j++) g[j]=W[a][(j-3*b)%(3*a)];
    if(!is_star(n,k,g)){ printf("check2: glued word fails n=%d\n",n); return 1; }
  }
  printf("check2 k=%d a=%d N0=%d (C1,C2%s): OK\n",k,a,N0, NMAX? ",C3":"");
  return 0;
}
