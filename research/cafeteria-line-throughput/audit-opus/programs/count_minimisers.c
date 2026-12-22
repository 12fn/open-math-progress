// own count of minimising permutations; first station fixed (rotation), mask of future stops
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int M; static unsigned long long hit;
static int cost_is_max(const int*w,int C){
  // particle system: state bit j = stop at station j+1; run whole periods until state repeats
  int seenT[8192]; static __thread int stamp[8192],tq[8192],cur; 
  static __thread int id; id++; (void)seenT;
  unsigned s=0; int T=0,q=0;
  for(;;){
    if(stamp[s]==id){ return (T-tq[s]) == C*(q-cur) ? 1: ( (T-tq[s])> C*(q-cur)? -1:0);}  // cur unused below
    stamp[s]=id; tq[s]=T; 
    // store q in separate array
    static __thread int qa[8192]; qa[s]=q;
    for(int i=0;i<M;i++){int k=w[i]; unsigned hi=s>>k<<k; // s already shifted: bit j = location j+1
      if(hi) s&=~(hi&-hi); else T++;
      s|=1u<<k; s>>=1; }
    q++;
    if(stamp[s]==id) cur=qa[s];
  }
}
static void rec(int*w,int d,unsigned used,int C){
  if(d==M){int r=cost_is_max(w,C); if(r<0){puts("EXCEEDS");exit(1);} if(r) {
    #pragma omp atomic
    hit++;} return;}
  for(int k=0;k<M;k++) if(!(used>>k&1)){w[d]=k;rec(w,d+1,used|1u<<k,C);}
}
int main(int c,char**v){int hi=atoi(v[1]);
 for(M=(c>2?atoi(v[2]):2);M<=hi;M++){hit=0;int C=(M+1)/2; 
  if(M<5){int w[16]={0};rec(w,1,1,C);}
  else{
  #pragma omp parallel for schedule(dynamic) collapse(3)
  for(int a=1;a<M;a++)for(int b=1;b<M;b++)for(int e=1;e<M;e++){ if(a==b||a==e||b==e)continue; int w[16]={0};w[1]=a;w[2]=b;w[3]=e;rec(w,4,1|1u<<a|1u<<b|1u<<e,C);} }
  double f=1;for(int i=2;i<M;i++)f*=i;
  printf("%d %llu (rot-counted %llu) frac %.10f\n",M,hit,hit*M,hit/f);fflush(stdout);}
}
