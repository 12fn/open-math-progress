// Checker 2 (C), written independently of comp/strip.c and check1.py.
// Reads a boundary-potential certificate and verifies, by direct enumeration from the L1-distance definition:
//  (1) listed states = all valid windows of K columns, (2) Q*wt(new column) - P + phi(old) <= phi(new) for all
//  valid windows of K+1 columns.  Weights are recomputed geometrically (cells of the L1 ball in rows <= c-1 for even K;
//  for odd K the area of the open diamond below y=c).  Prints OK or FAIL.
// Optional arg "tight": print the list of tight windows (for the k=3 structure check done by tightcheck.py).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXS 4000000
typedef unsigned long long u64;
static int K,R; static long long P,Q; static int W[64];
typedef struct { u64 key[9]; long long phi; } St;
static St *st; static long N;
static int cmp(const void*a,const void*b){ return memcmp(((St*)a)->key,((St*)b)->key,sizeof(u64)*9); }
static long find(u64*key){ St x; memset(&x,0,sizeof x); memcpy(x.key,key,sizeof(u64)*K); St*r=bsearch(&x,st,N,sizeof(St),cmp); return r? r-st : -1; }
static int px[200],py[200],np; // points of current window
static int colok(u64 m,int col){ // can column 'col' with mask m be appended, given points px,py (columns < col)?
  int ys[64],n=0; for(int y=0;y<R;y++) if(m>>y&1) ys[n++]=y;
  for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) if(ys[b]-ys[a]<K+1) return 0;
  for(int a=0;a<n;a++) for(int i=0;i<np;i++){ int d=abs(col-px[i])+abs(ys[a]-py[i]); if(d<K+1) return 0; }
  return 1; }
static u64 *cols; static long ncols; static long nwinK=0,nwinK1=0,ntight=0; static int fail=0,showtight=0;
static u64 cur[10];
static void rec(int col){
  if(col==K){ nwinK++; if(find(cur)<0){ fail=1; printf("FAIL: valid K-window missing from certificate\n"); } }
  if(col==K+1){ nwinK1++; long a=find(cur), b=find(cur+1); if(a<0||b<0){fail=1;return;}
    long long w=0; for(int y=0;y<R;y++) if(cur[K]>>y&1) w+=W[y];
    long long sl=st[b].phi-st[a].phi-(Q*w-P); if(sl<0){ fail=1; printf("FAIL: inequality violated\n"); }
    if(sl==0){ ntight++; if(showtight){ printf("T"); for(int i=0;i<=K;i++) printf(" %llu",cur[i]); printf("\n"); } }
    return; }
  for(long c=0;c<ncols;c++){ u64 m=cols[c]; if(!colok(m,col)) continue;
    int save=np; for(int y=0;y<R;y++) if(m>>y&1){ px[np]=col; py[np]=y; np++; }
    cur[col]=m; rec(col+1); np=save; }
}
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); if(!f) return 2; showtight=argc>2&&!strcmp(argv[2],"tight");
  if(fscanf(f,"k %d rows %d p %lld q %lld weights",&K,&R,&P,&Q)!=4) return 2;
  for(int i=0;i<R;i++) if(fscanf(f,"%d",&W[i])!=1) return 2;
  if(fscanf(f," states %ld",&N)!=1) return 2;
  if(Q<=0||K>8||R>40) return 2;
  // geometric weights
  int r=(K%2==0)?K/2:(K+1)/2, c=R-r;
  for(int y=0;y<R;y++){ int g=0;
    if(K%2==0){ for(int j=-r;j<=r;j++) if(y+j<=c-1) g+=2*(r-abs(j))+1; }
    else { int h=c-y; if(h>=r) g=2*r*r; else if(h>=0) g=2*r*r-(r-h)*(r-h); else if(h>=-r) g=(r+h)*(r+h); else g=0; }
    if(g!=W[y]){ printf("FAIL: weight of row %d is %d, geometric weight is %d\n",y,W[y],g); return 1; } }
  st=calloc(N,sizeof(St)); long long mn=0,mx=0;
  for(long i=0;i<N;i++){ for(int j=0;j<K;j++) if(fscanf(f,"%llu",&st[i].key[j])!=1){printf("FAIL: parse\n");return 1;} if(fscanf(f,"%lld",&st[i].phi)!=1){printf("FAIL: parse\n");return 1;}
    if(i==0||st[i].phi<mn) mn=st[i].phi; if(i==0||st[i].phi>mx) mx=st[i].phi; }
  qsort(st,N,sizeof(St),cmp);
  for(long i=1;i<N;i++) if(cmp(&st[i-1],&st[i])==0){ printf("FAIL: duplicate state\n"); return 1; }
  cols=malloc(sizeof(u64)*MAXS); ncols=0;
  for(u64 m=0;m<(1ULL<<R);m++){ np=0; if(colok(m,0)){ if(ncols>=MAXS) return 2; cols[ncols++]=m; } }
  np=0; rec(0);
  if(nwinK!=N){ fail=1; printf("FAIL: certificate has %ld states, there are %ld valid K-windows\n",N,nwinK); }
  if(fail){ printf("FAIL[check2] %s\n",argv[1]); return 1; }
  printf("OK[check2] %s: k=%d rows=%d states=%ld windows(K+1 cols)=%ld tight=%ld: weighted mean <= %lld/%lld; waste >= %lld/%lld; potential range %lld\n",
     argv[1],K,R,N,nwinK1,ntight,P,Q,(long long)R*Q-P,Q,mx-mn);
  return 0;
}
