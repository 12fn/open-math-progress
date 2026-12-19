/* Adapted from research/rainbow-domination-p6tt/audit/rtmb.c, commit
   4b4bab0f0285435e5f7a6cb89e4187e816a97a47. Emits the sparse edges only. */
/* Independent referee transfer-matrix for singleton rainbow k-domination of P(6t,t), k=2,3.
   Row state per row r (of 6) after a column: 0 = uncoloured & satisfied (k=2 only),
   1..k = outer vertex coloured c, k+1..2k = uncoloured, still needs colour (x = val-k) from right neighbour.
   Encoded base Q = 2k+1 for k=2 (0..4), for k=3 we skip value 0: Q = 2k+1 = 7 but state 0 unused -> use Q=6 with an offset to keep code simple.
   Usage: edges k */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
int K,Q,N; int OFF;
static int pw[7];
static inline int digit(int s,int r){return (s/pw[r])%Q+OFF;}
/* row option table: for inner colouring tau (6 values) */
typedef struct {int b; int cost;} opt;
int main(int argc,char**argv){
  K=atoi(argv[1]); OFF=(K==3); Q=2*K+1-OFF; N=1; for(int r=0;r<6;r++){pw[r]=N;N*=Q;}
  int full=(1<<K)-1;
  /* Build each row of T and emit its finite entries. */
  uint8_t *dense=malloc(N); /* cost, 255 = inf */
  /* enumerate taus */
  int ntau=1; for(int r=0;r<6;r++) ntau*=(K+1);
  int (*taus)[6]=malloc(sizeof(int[6])*ntau); int req[4096][6]; int nt=0;
  for(int c=0;c<ntau;c++){ int t[6],x=c; for(int r=0;r<6;r++){t[r]=x%(K+1);x/=(K+1);}
    int ok=1; int rq[6];
    for(int r=0;r<6;r++){ rq[r]=-1; if(t[r]==0){ int seen=0; int a=t[(r+5)%6], b=t[(r+1)%6]; if(a) seen|=1<<(a-1); if(b) seen|=1<<(b-1);
        int miss=full&~seen; int pc=__builtin_popcount(miss); if(pc>1) ok=0; else if(pc==1) rq[r]=__builtin_ctz(miss)+1; else rq[r]=0; } }
    if(ok){ memcpy(taus[nt],t,sizeof(t)); memcpy(req[nt],rq,sizeof(rq)); nt++; } }
  fprintf(stderr,"k=%d N=%d valid inner colourings=%d\n",K,N,nt);
  for(int s=0;s<N;s++){
    memset(dense,255,N);
    int d[6]; for(int r=0;r<6;r++) d[r]=digit(s,r);
    for(int ti=0;ti<nt;ti++){
      int *t=taus[ti], *rq=req[ti];
      opt o[6][8]; int no[6];
      int dead=0;
      for(int r=0;r<6;r++){ no[r]=0;
        for(int sg=0;sg<=K;sg++){
          /* need from previous column */
          if(d[r]>K && sg!=d[r]-K) continue;
          /* inner requirement: if inner uncoloured requires colour c from u (rq>0) */
          if(rq[r]>0 && sg!=rq[r]) continue;
          int b, cost=(sg>0)+(t[r]>0);
          if(sg>0) b=sg; else {
            int seen=0; if(d[r]>=1 && d[r]<=K) seen|=1<<(d[r]-1); if(t[r]) seen|=1<<(t[r]-1);
            int miss=full&~seen; int pc=__builtin_popcount(miss);
            if(pc>1) continue; if(pc==0 && OFF) continue; b = pc==0 ? 0 : K+__builtin_ctz(miss)+1; }
          /* dedup */
          int f=0; for(int i=0;i<no[r];i++) if(o[r][i].b==b){ if(cost<o[r][i].cost) o[r][i].cost=cost; f=1;}
          if(!f){o[r][no[r]].b=b;o[r][no[r]].cost=cost;no[r]++;}
        }
        if(no[r]==0){dead=1;break;}
      }
      if(dead) continue;
      /* enumerate product */
      int idx[6]={0,0,0,0,0,0};
      while(1){ int sp=0,c=0; for(int r=0;r<6;r++){ sp+=(o[r][idx[r]].b-OFF)*pw[r]; c+=o[r][idx[r]].cost; }
        if(c<dense[sp]) dense[sp]=c;
        int r=0; while(r<6){ idx[r]++; if(idx[r]<no[r]) break; idx[r]=0; r++; } if(r==6) break; }
    }
    for(int j=0;j<N;j++) if(dense[j]!=255){fwrite(&s,2,1,stdout);fwrite(&j,2,1,stdout);fwrite(&dense[j],1,1,stdout);}
  }
}
