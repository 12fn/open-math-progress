// Implementation A: dense min-plus transfer matrix for singleton rainbow k-domination of P(6t,t).
// State per row r (outer vertex u_j^r after column j is fully decided):
//   code c in [0,k): coloured c+1
//   k=2: 2 = uncoloured, satisfied; 3 = uncoloured needs colour 1 from right; 4 = needs colour 2
//   k=3: 3,4,5 = uncoloured, needs colour 1,2,3 from the right (satisfied is impossible)
// T[s][s'] = min cost (#coloured outer + #coloured inner in the new column), 255 = infeasible.
// gamma(t) = min_s T^t[s][rho(s)], rho(s)[r] = s[r+1].
// (variant tmsq: full dense matrices, only the products needed to test T^(KK+p) = c + T^KK)
// Usage: tmsq K   (K=2: KK=22,p=8;  K=3: KK=8,p=6)   -- prints gamma(t), base, max spread, hash of normalised T^t, periodicity hits
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <immintrin.h>
#include <omp.h>
typedef uint8_t u8;
static int K, Q, N, NC; // Q = per-row states, N = Q^6, NC=(K+1)^6
static size_t STR;
static inline u8* alloc_mat(){ u8* p=(u8*)aligned_alloc(64, (size_t)N*STR); if(!p){perror("alloc");exit(1);} memset(p,255,(size_t)N*STR); return p; }
static void dec(int x,int base,int*d){ for(int r=0;r<6;r++){d[r]=x%base;x/=base;} }
static int enc(const int*d,int base){ int x=0; for(int r=5;r>=0;r--) x=x*base+d[r]; return x; }
// need code for uncoloured with seen mask m (bits 0..k-1): returns per-row state or -1
static int ustate(int m){
  int full=(1<<K)-1, need=full&~m; int pc=__builtin_popcount(need);
  if(K==2){ if(pc==0) return 2; if(pc==1) return need==1?3:4; return -1; }
  else { if(pc==1) return 3+__builtin_ctz(need); return -1; }
}
static uint64_t hashmat(const u8*M){ uint64_t h=1469598103934665603ULL; for(int i=0;i<N;i++){ const u8*row=M+(size_t)i*STR; for(int j=0;j<N;j++){ h^=row[j]; h*=1099511628211ULL; } } return h; }
static void mul(const u8*A,const u8*B,u8*C){
  const int IB=16;
  #pragma omp parallel for schedule(dynamic,1)
  for(int i0=0;i0<N;i0+=IB){
    int i1=i0+IB<N?i0+IB:N;
    for(int i=i0;i<i1;i++) memset(C+(size_t)i*STR,255,STR);
    for(int k=0;k<N;k++){
      const u8*b=B+(size_t)k*STR;
      for(int i=i0;i<i1;i++){
        u8 a=A[(size_t)i*STR+k]; if(a==255) continue;
        __m512i va=_mm512_set1_epi8((char)a); u8*c=C+(size_t)i*STR;
        for(size_t j=0;j<STR;j+=64){
          __m512i x=_mm512_adds_epu8(va,_mm512_load_si512((const void*)(b+j)));
          _mm512_store_si512((void*)(c+j),_mm512_min_epu8(x,_mm512_load_si512((const void*)(c+j))));
        }
      }
    }
  }
}
// normalise: subtract min finite; return min; report max finite after
static int normalise(u8*M,int*maxf){
  int mn=255,mx=0;
  for(int i=0;i<N;i++){ u8*row=M+(size_t)i*STR; for(int j=0;j<N;j++){ if(row[j]<mn) mn=row[j]; } }
  for(int i=0;i<N;i++){ u8*row=M+(size_t)i*STR; for(int j=0;j<N;j++){ if(row[j]!=255){ row[j]-=mn; if(row[j]>mx) mx=row[j]; } } for(size_t j=N;j<STR;j++) row[j]=255; }
  *maxf=mx; return mn;
}
int main(int argc,char**argv){
  K=atoi(argv[1]); int TMAX=atoi(argv[2]); int RING=argc>3?atoi(argv[3]):24;
  Q=(K==2)?5:6; N=1; NC=1; for(int r=0;r<6;r++){N*=Q;NC*=(K+1);} STR=((size_t)N+63)/64*64;
  omp_set_num_threads(getenv("NT")?atoi(getenv("NT")):4);
  // g[alpha][s'] : alpha = colours of previous column (0=uncoloured, c=colour)
  std::vector<u8> g((size_t)NC*N,255);
  int full=(1<<K)-1;
  for(int si=0;si<NC;si++){ int sg[6]; dec(si,K+1,sg);
    for(int ti=0;ti<NC;ti++){ int tau[6]; dec(ti,K+1,tau); bool ok=true; int cost=0;
      for(int r=0;r<6&&ok;r++){ if(sg[r])cost++; if(tau[r])cost++; else { int m=0; int a=tau[(r+5)%6],b=tau[(r+1)%6],c=sg[r]; if(a)m|=1<<(a-1); if(b)m|=1<<(b-1); if(c)m|=1<<(c-1); if(m!=full) ok=false; } }
      if(!ok) continue;
      for(int ai=0;ai<NC;ai++){ int al[6]; dec(ai,K+1,al); int sp[6]; bool ok2=true;
        for(int r=0;r<6;r++){ if(sg[r]) sp[r]=sg[r]-1; else { int m=0; if(al[r])m|=1<<(al[r]-1); if(tau[r])m|=1<<(tau[r]-1); int u=ustate(m); if(u<0){ok2=false;break;} sp[r]=u; } }
        if(!ok2) continue; int e=enc(sp,Q); u8&x=g[(size_t)ai*N+e]; if(cost<x) x=cost; }
    } }
  u8*T=alloc_mat();
  std::vector<int> colof(N), rho(N);
  for(int s=0;s<N;s++){ int d[6],c[6],d2[6]; dec(s,Q,d); for(int r=0;r<6;r++){ c[r]=d[r]<K?d[r]+1:0; d2[r]=d[(r+1)%6]; } colof[s]=enc(c,K+1); rho[s]=enc(d2,Q); }
  long nfin=0;
  for(int s=0;s<N;s++){ int d[6]; dec(s,Q,d); int need[6]; for(int r=0;r<6;r++){ need[r]=-1; if(K==2){ if(d[r]>=3) need[r]=d[r]-3; } else if(d[r]>=3) need[r]=d[r]-3; }
    for(int sp=0;sp<N;sp++){ int e[6]; dec(sp,Q,e); bool ok=true; for(int r=0;r<6;r++) if(need[r]>=0 && e[r]!=need[r]){ok=false;break;}
      if(ok){ u8 v=g[(size_t)colof[s]*N+sp]; T[(size_t)s*STR+sp]=v; if(v!=255) nfin++; } } }
  fprintf(stderr,"K=%d N=%d finite entries of T: %ld\n",K,N,nfin);

  auto prod=[&](const u8*A,long ba,const u8*B,long bb,long*bc)->u8*{ u8*C=alloc_mat(); mul(A,B,C); int mx; int mn=normalise(C,&mx); if(mx>120){fprintf(stderr,"spread\n");exit(2);} *bc=ba+bb+mn; return C; };
  auto report=[&](const char*name,const u8*M,long b){ long ninf=0; for(int i=0;i<N;i++){ const u8*row=M+(size_t)i*STR; for(int j=0;j<N;j++) if(row[j]==255) ninf++; }
     int best=255; for(int s=0;s<N;s++){ u8 v=M[(size_t)s*STR+rho[s]]; if(v<best) best=v; }
     printf("%s base=%ld ninf=%ld twisted_trace=%ld hash=%016lx\n",name,b,ninf,best==255?-1:b+best,(unsigned long)hashmat(M)); fflush(stdout); };
  int mx; long b1=normalise(T,&mx); report("T^1",T,b1);
  long b2,b4,b8; u8*T2=prod(T,b1,T,b1,&b2); report("T^2",T2,b2);
  u8*T4=prod(T2,b2,T2,b2,&b4); report("T^4",T4,b4);
  u8*T8=prod(T4,b4,T4,b4,&b8); report("T^8",T8,b8);
  if(K==3){
    long b6,b14; u8*T6=prod(T4,b4,T2,b2,&b6); report("T^6",T6,b6);
    u8*T14=prod(T8,b8,T6,b6,&b14); report("T^14",T14,b14);
    printf("FULL CHECK T^14 == T^8 + c: %s, c=%ld\n", memcmp(T8,T14,(size_t)N*STR)==0?"EQUAL":"DIFFERENT", b14-b8);
  } else {
    long b16,b6,b22,b30; u8*T16=prod(T8,b8,T8,b8,&b16); report("T^16",T16,b16);
    u8*T6=prod(T4,b4,T2,b2,&b6); report("T^6",T6,b6);
    u8*T22=prod(T16,b16,T6,b6,&b22); report("T^22",T22,b22);
    u8*T30=prod(T22,b22,T8,b8,&b30); report("T^30",T30,b30);
    printf("FULL CHECK T^30 == T^22 + c: %s, c=%ld\n", memcmp(T22,T30,(size_t)N*STR)==0?"EQUAL":"DIFFERENT", b30-b22);
  }
  return 0;
}
