// Independent brute force: for each sum n, compute D(state) = min pours to empty a vessel,
// over unordered triples (x<=y<=z), x+y+z=n, x>=0. Pour: pick x<=y, -> (2x, y-x).
// Reports the max D over states of sum n (states with D>cap reported as cap+1).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int n;
static unsigned char *D; // indexed by (x,y) with x<=y<=z
static int W;
static inline int idx(int a,int b,int c){ // sort
  int t; if(a>b){t=a;a=b;b=t;} if(b>c){t=b;b=c;c=t;} if(a>b){t=a;a=b;b=t;}
  return a*W+b; }
int maxD(int nn,int cap){
  n=nn; W=n+1; D=realloc(D,(size_t)W*W);
  memset(D,255,(size_t)W*W);
  for(int x=0;3*x<=n;x++) for(int y=x;x+y<=n-y;y++){int z=n-x-y; (void)z;
    if(x==0) D[x*W+y]=0; }
  for(int p=1;p<=cap;p++){
    int changed=0;
    for(int x=0;3*x<=n;x++) for(int y=x;x+y<=n-y;y++){int z=n-x-y;
      if(D[x*W+y]!=255) continue;
      int v[3]={x,y,z}; int ok=0;
      for(int i=0;i<3&&!ok;i++) for(int j=i+1;j<3&&!ok;j++){
        int a=v[i],b=v[j],c=v[3-i-j]; if(a>b){int t=a;a=b;b=t;}
        int ch=idx(2*a,b-a,c); unsigned char d=D[ch];
        if(d!=255 && d<=p-1) ok=1; }
      if(ok){D[x*W+y]=p;changed=1;} }
    if(!changed) break; }
  int m=0;
  for(int x=0;3*x<=n;x++) for(int y=x;x+y<=n-y;y++){int d=D[x*W+y]; if(d==255) d=cap+1; if(d>m)m=d;}
  return m; }
int main(int argc,char**argv){
  int Nmax=atoi(argv[1]); double hi=atof(argv[2]);
  int Nmin=argc>3?atoi(argv[3]):1; for(int N=Nmin;N<=Nmax;N++){
    int U=1<<(N-1); int h=-1; int firstbad=-1;
    // h(N) = largest n s.t. all states of sum n are N-pourable; scan n=1..hi*U and beyond-check
    int top=(int)(hi*U)+8;
    int lastgood=-1;
    int s0=(argc>4)?5*U:1; for(int s=s0;s<=top;s++){ int m=maxD(s,N); if(m<=N) lastgood=s; else if(firstbad<0) firstbad=s; }
    printf("N=%d 5*2^(N-1)=%d lastgood<=%d:%d firstbad:%d %s\n",N,5*U,top,lastgood,firstbad,
      (lastgood==5*U)?"OK":"MISMATCH");
    fflush(stdout);
  }
}
