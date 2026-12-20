/* Exact F_n via the pointer-graph criterion, evaluated differently from forest.py/graphs.py:
   - acyclic-choice counts via the directed matrix-forest theorem (Bareiss determinant),
   - the disjoint (a,b) pair sum by direct submask enumeration (3^(n(n-1)) terms), no zeta transform.
   a_ij=1: man i prefers woman j to his partner woman i.  b_ij=1: woman j prefers man i to her partner man j.
   I stable <=> a & b == 0.  Usage: exact n */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static int n, m, bit[6][6];
static long long fact[8];
static long long det(long long A[6][6], int k){ /* Bareiss, exact for small ints */
  long long prev=1, sign=1;
  for(int c=0;c<k;c++){
    int p=c; while(p<k && A[p][c]==0)p++; if(p==k) return 0;
    if(p!=c){ for(int x=0;x<k;x++){long long t=A[c][x];A[c][x]=A[p][x];A[p][x]=t;} sign=-sign; }
    for(int r=c+1;r<k;r++){ for(int x=c+1;x<k;x++){ A[r][x]=(A[r][x]*A[c][c]-A[r][c]*A[c][x]); if(A[r][x]%prev){fprintf(stderr,"bareiss\n");exit(1);} A[r][x]/=prev; } A[r][c]=0; }
    prev=A[c][c];
  }
  return sign*A[k-1][k-1];
}
/* number of acyclic choice functions: S[v] bitmask of choices of vertex v (no loops) */
static long long acyclic(const int*S){
  int idx[6], k=0; for(int v=0;v<n;v++) idx[v]= S[v]? k++ : -1;
  if(k==0) return 1;
  long long A[6][6]={{0}};
  for(int v=0;v<n;v++) if(idx[v]>=0){ A[idx[v]][idx[v]]=__builtin_popcount(S[v]);
    for(int u=0;u<n;u++) if((S[v]>>u&1) && idx[u]>=0) A[idx[v]][idx[u]]-=1; }
  return det(A,k);
}
static long long acyclic_brute(const int*S){ long long cnt=0; int ch[6]; int opts[6][6],no[6];
  for(int v=0;v<n;v++){no[v]=0; for(int u=0;u<n;u++) if(S[v]>>u&1) opts[v][no[v]++]=u;}
  int c[6]={0};
  for(;;){ for(int v=0;v<n;v++) ch[v]= no[v]? opts[v][c[v]] : -1;
    int ok=1; for(int v=0;v<n&&ok;v++){ int x=v,steps=0; while(x>=0 && steps<=n){x=ch[x];steps++;} if(x>=0) ok=0; }
    cnt+=ok; int t=0; while(t<n && (no[t]==0 || ++c[t]==no[t])){c[t]=0;t++;} if(t==n) break; }
  return cnt; }
static void print128(u128 x){ char b[64]; int p=63; b[p]=0; if(!x){puts("0");return;} while(x){b[--p]='0'+(int)(x%10);x/=10;} printf("%s",b+p); }
int main(int argc,char**argv){
  n=atoi(argv[1]); m=n*(n-1); int k=0;
  for(int i=0;i<n;i++)for(int j=0;j<n;j++) bit[i][j]= i==j? -1 : k++;
  fact[0]=1; for(int i=1;i<8;i++)fact[i]=fact[i-1]*i;
  long long L=1; for(int x=2;x<n;x++){ long long g=L,h=x; while(h){long long t=g%h;g=h;h=t;} L=L/g*x; }
  uint32_t M=1u<<m; long long *f=malloc(sizeof(long long)*M), *g=malloc(sizeof(long long)*M);
  for(uint32_t a=0;a<M;a++){
    int row[6]={0}, col[6]={0}; /* row[i]: women j with bit (i,j); col[j]: men i with bit (i,j) */
    for(int i=0;i<n;i++)for(int j=0;j<n;j++) if(i!=j && (a>>bit[i][j]&1)){row[i]|=1<<j; col[j]|=1<<i;}
    long long Crow=1,Ccol=1,Srow=1,Scol=1;
    for(int v=0;v<n;v++){ int r=__builtin_popcount(row[v]), c=__builtin_popcount(col[v]);
      Crow*=fact[r]*fact[n-1-r]; Ccol*=fact[c]*fact[n-1-c];
      Srow*= L/(r?r:1); Scol*= L/(c?c:1); }
    long long Gcol=acyclic(col), Grow=acyclic(row);
    if(n<=4 && (a%97==0)){ if(Gcol!=acyclic_brute(col)||Grow!=acyclic_brute(row)){fprintf(stderr,"MTT mismatch\n");return 1;} }
    /* as a (men's above-partner sets = rows): men's lists Crow, women's pointers choose from col[j] */
    f[a]=Crow*Gcol*Scol;
    /* as b (women's above-partner sets = cols): women's lists Ccol, men's pointers choose from row[i] */
    g[a]=Ccol*Grow*Srow;
  }
  u128 tot=0; uint32_t full=M-1;
  for(uint32_t a=0;a<M;a++){ if(!f[a]) continue; uint32_t comp=full&~a; u128 in=0;
    for(uint32_t b=comp;;b=(b-1)&comp){ in+=(u128)g[b]; if(!b)break; }
    tot+=(u128)f[a]*in; }
  u128 den=1; for(int i=0;i<2*n;i++) den*=(u128)L;
  if(tot%den){printf("non-integral!\n");return 1;}
  u128 F=tot/den; printf("n=%d F_n=",n); print128(F); printf(" a(n)="); print128(F*(u128)fact[n]); printf("\n");
  return 0;
}
