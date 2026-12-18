// Verifies Theorems 2,3,4 numerically: for each n in [NMIN,NMAX], M = max{M: 5*2^M < n},
// w(n) = (1, floor(2n/5), n-1-floor(2n/5)).  Computes by exhaustive level-by-level search whether
// some state with two equal entries is reachable from w(n) in <= M pouring steps ("unsafe").
// Prediction (Theorem 4 of proof.md, exact): w(n) is M-safe  <=>  n odd, or n even and there is no
// k = 2 (mod 4), 2 <= k <= M-1 with 2^(k+1) | n - 2^(M-k) and n - 2^(M-k) < 6*2^M.
// Any n where prediction and exhaustive search disagree is printed as COUNTEREXAMPLE.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
static int cmp(const void*a,const void*b){u64 x=*(u64*)a,y=*(u64*)b;return x<y?-1:x>y;}
static u64 *cur,*nxt; static size_t cap=1<<22;
static inline u64 pack(u64 a,u64 b,u64 c){ // sort
  u64 t; if(a>b){t=a;a=b;b=t;} if(b>c){t=b;b=c;c=t;} if(a>b){t=a;a=b;b=t;} return (a<<32)|b; }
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
int main(int argc,char**argv){ u64 NMIN=atoll(argv[1]),NMAX=atoll(argv[2]); u64 STEP=argc>3?atoll(argv[3]):1;
  cur=malloc(cap*8);nxt=malloc(cap*8); long nodd=0,nbig=0,ncrit=0,nflag=0,nflagbad=0,bad=0;
  for(u64 n=NMIN;n<=NMAX;n+=STEP){ if(n<6)continue; int M=0; while(5*(1ULL<<(M+1))<n)M++; u64 U=1ULL<<M;
    int r=unsafe(n,1,(2*n)/5,M); int pred;
    if(n&1){pred=1;nodd++;}     else { int flag=0; for(int k=2;k<=M-1;k+=4) if(((n-(1ULL<<(M-k)))%(1ULL<<(k+1)))==0 && (n-(1ULL<<(M-k)))<6*U) flag=1; pred=!flag; if(flag){nflag++; if(r)nflagbad++;} else ncrit++; }
    if(pred!=(r==0)){bad++; printf("COUNTEREXAMPLE n=%llu M=%d equal pair at step %d\n",(unsigned long long)n,M,r-1);} }
  printf("range [%llu,%llu] step %llu: odd=%ld evenbig=%ld evencrit=%ld (all predicted safe) counterexamples=%ld ; flagged=%ld of which unsafe=%ld\n",
    (unsigned long long)NMIN,(unsigned long long)NMAX,(unsigned long long)STEP,nodd,nbig,ncrit,bad,nflag,nflagbad);
  return bad!=0; }
