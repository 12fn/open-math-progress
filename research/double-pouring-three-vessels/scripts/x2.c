// For n = 0 mod 8 in the residual range: which odd P near 3n/10 (and near n/5) make (2,P,n-2-P) M-safe?
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
static int cmp(const void*a,const void*b){u64 x=*(u64*)a,y=*(u64*)b;return x<y?-1:x>y;}
static u64 *cur,*nxt; static size_t cap=1<<22;
static inline u64 pack(u64 a,u64 b,u64 c){ u64 t; if(a>b){t=a;a=b;b=t;} if(b>c){t=b;b=c;c=t;} if(a>b){t=a;a=b;b=t;} return (a<<32)|b; }
int unsafe(u64 n,u64 a0,u64 b0,int M){ size_t nc=1; cur[0]=pack(a0,b0,n-a0-b0);
  for(int s=0;;s++){
    for(size_t i=0;i<nc;i++){ u64 a=cur[i]>>32,b=cur[i]&0xffffffffu,c=n-a-b; if(a==b||b==c) return s+1; }
    if(s==M) return 0;
    size_t nn=0;
    for(size_t i=0;i<nc;i++){ u64 a=cur[i]>>32,b=cur[i]&0xffffffffu,c=n-a-b;
      if(nn+3>cap){cap*=2;cur=realloc(cur,cap*8);nxt=realloc(nxt,cap*8);}
      nxt[nn++]=pack(2*a,b-a,c); nxt[nn++]=pack(2*a,b,c-a); nxt[nn++]=pack(a,2*b,c-b); }
    qsort(nxt,nn,8,cmp); size_t k=0; for(size_t i=0;i<nn;i++) if(i==0||nxt[i]!=nxt[i-1]) nxt[k++]=nxt[i];
    u64*t=cur;cur=nxt;nxt=t; nc=k; } }
int main(int argc,char**argv){ u64 NMIN=atoll(argv[1]),NMAX=atoll(argv[2]); int W=argc>3?atoi(argv[3]):12; u64 X=argc>4?atoll(argv[4]):2;
  cur=malloc(cap*8);nxt=malloc(cap*8);
  for(u64 n=NMIN;n<=NMAX;n+=8){ int M=0; while(5*(1ULL<<(M+1))<n)M++; u64 U=1ULL<<M; if(4*n>=25*U) continue;
    int e=__builtin_ctzll(n);
    printf("n=%llu e=%d lam=%.4f | near 3n/10 (frac %.1f):",(unsigned long long)n,e,n/(5.0*U),3.0*n/10-(u64)(3*n/10));
    long c0=(3*n)/10; for(long P=c0-W;P<=c0+W;P++){ if(P%2==0)continue; if(!unsafe(n,X,P,M)) printf(" %+ld",P-c0); }
    printf(" | near n/5 (frac %.1f):",n/5.0-(u64)(n/5));
    c0=n/5; for(long P=c0-W;P<=c0+W;P++){ if(P%2==0)continue; if(!unsafe(n,X,P,M)) printf(" %+ld",P-c0); }
    printf("\n"); }
  return 0; }
