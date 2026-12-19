// Implementation A: dense min-plus transfer matrix for singleton rainbow k-domination of P(6t,t).
// State per row r (outer vertex u_j^r after column j is fully decided):
//   code c in [0,k): coloured c+1
//   k=2: 2 = uncoloured, satisfied; 3 = uncoloured needs colour 1 from right; 4 = needs colour 2
//   k=3: 3,4,5 = uncoloured, needs colour 1,2,3 from the right (satisfied is impossible)
// T[s][s'] = min cost (#coloured outer + #coloured inner in the new column), 255 = infeasible.
// gamma(t) = min_s T^t[s][rho(s)], rho(s)[r] = s[r+1].
// (sparse variant tms: rows only for orbit representatives under rotation x colour permutations)
// Usage: tms K TMAX [ring]   -- prints gamma(t), base, max spread, hash of normalised T^t, periodicity hits
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <immintrin.h>
#include <omp.h>
typedef uint8_t u8;
static int MUT=0; static int K, Q, N, NC; // Q = per-row states, N = Q^6, NC=(K+1)^6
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
  MUT=getenv("MUT")?atoi(getenv("MUT")):0; K=atoi(argv[1]); int TMAX=atoi(argv[2]); int RING=argc>3?atoi(argv[3]):24;
  Q=(K==2)?5:6; N=1; NC=1; for(int r=0;r<6;r++){N*=Q;NC*=(K+1);} STR=((size_t)N+63)/64*64;
  omp_set_num_threads(getenv("NT")?atoi(getenv("NT")):4);
  // g[alpha][s'] : alpha = colours of previous column (0=uncoloured, c=colour)
  std::vector<u8> g((size_t)NC*N,255);
  int full=(1<<K)-1;
  for(int si=0;si<NC;si++){ int sg[6]; dec(si,K+1,sg);
    for(int ti=0;ti<NC;ti++){ int tau[6]; dec(ti,K+1,tau); bool ok=true; int cost=0;
      for(int r=0;r<6&&ok;r++){ if(sg[r])cost++; if(tau[r])cost++; else { int m=0; int a=tau[(r+5)%6],b=tau[(r+1)%6],c=sg[r]; if(a)m|=1<<(a-1); if(b)m|=1<<(b-1); if(c)m|=1<<(c-1); if(m!=full && MUT!=1) ok=false; } }
      if(!ok) continue;
      for(int ai=0;ai<NC;ai++){ int al[6]; dec(ai,K+1,al); int sp[6]; bool ok2=true;
        for(int r=0;r<6;r++){ if(sg[r]) sp[r]=sg[r]-1; else { int m=0; if(al[r])m|=1<<(al[r]-1); if(tau[r])m|=1<<(tau[r]-1); int u=ustate(m); if(u<0){ok2=false;break;} sp[r]=u; } }
        if(!ok2) continue; int e=enc(sp,Q); u8&x=g[(size_t)ai*N+e]; if(cost<x) x=cost; }
    } }
  u8*T=alloc_mat();
  std::vector<int> colof(N), rho(N);
  for(int s=0;s<N;s++){ int d[6],c[6],d2[6]; dec(s,Q,d); for(int r=0;r<6;r++){ c[r]=d[r]<K?d[r]+1:0; d2[r]=d[(r+1)%6]; } colof[s]=enc(c,K+1); rho[s]=enc(d2,Q); }
  std::vector<int> rho0=rho; if(MUT==2) for(int s=0;s<N;s++) rho0[s]=s;
  long nfin=0;
  for(int s=0;s<N;s++){ int d[6]; dec(s,Q,d); int need[6]; for(int r=0;r<6;r++){ need[r]=-1; if(K==2){ if(d[r]>=3) need[r]=d[r]-3; } else if(d[r]>=3) need[r]=d[r]-3; }
    for(int sp=0;sp<N;sp++){ int e[6]; dec(sp,Q,e); bool ok=true; for(int r=0;r<6;r++) if(MUT!=3 && need[r]>=0 && e[r]!=need[r]){ok=false;break;}
      if(ok){ u8 v=g[(size_t)colof[s]*N+sp]; T[(size_t)s*STR+sp]=v; if(v!=255) nfin++; } } }
  fprintf(stderr,"K=%d N=%d finite entries of T: %ld\n",K,N,nfin);

  // sparse T by source
  std::vector<int> ptr(N+1,0); std::vector<int> dst; std::vector<u8> cst;
  for(int s=0;s<N;s++){ const u8*row=T+(size_t)s*STR; for(int j=0;j<N;j++) if(row[j]!=255){ dst.push_back(j); cst.push_back(row[j]); } ptr[s+1]=dst.size(); }
  free(T);
  // orbit representatives: rotation and colour permutations
  std::vector<std::vector<int>> gens; gens.push_back(rho);
  { int perm[3]={0,1,2}; 
    for(int a=0;a<K;a++) for(int b=a+1;b<K;b++){ // transpositions (a b)
      std::vector<int> g(N); for(int s=0;s<N;s++){ int d[6]; dec(s,Q,d); for(int r=0;r<6;r++){ int x=d[r]; int c = x<K? x : (K==2 && x==2 ? -1 : x-3); int off = x<K?0:3; if(c>=0){ if(c==a)c=b; else if(c==b)c=a; d[r]=off+c; } } g[s]=enc(d,Q); } gens.push_back(g); } (void)perm; }
  std::vector<char> seen(N,0); std::vector<int> reps;
  for(int s=0;s<N;s++){ if(seen[s]) continue; reps.push_back(s); std::vector<int> st{s}; seen[s]=1; while(!st.empty()){ int x=st.back(); st.pop_back(); for(auto&g:gens){ int y=g[x]; if(!seen[y]){seen[y]=1; st.push_back(y);} } } }
  int R=reps.size(); fprintf(stderr,"nnz=%zu reps=%d\n",dst.size(),R);
  size_t SZ=(size_t)R*N;
  std::vector<u8*> ring(RING,nullptr); std::vector<long> rbase(RING,0);
  u8*V=(u8*)malloc(SZ); memset(V,255,SZ); for(int i=0;i<R;i++) V[(size_t)i*N+reps[i]]=0;
  u8*W=(u8*)malloc(SZ); long base=0;
  for(int t=1;t<=TMAX;t++){
    #pragma omp parallel for schedule(dynamic,8)
    for(int i=0;i<R;i++){ const u8*v=V+(size_t)i*N; u8*w=W+(size_t)i*N; memset(w,255,N);
      for(int s=0;s<N;s++){ unsigned a=v[s]; if(a==255) continue; for(int e=ptr[s];e<ptr[s+1];e++){ unsigned x=a+cst[e]; if(x<w[dst[e]]) w[dst[e]]=x; } } }
    int mn=255,mx=0; long ninf=0;
    for(size_t x=0;x<SZ;x++) if(W[x]<mn) mn=W[x];
    for(size_t x=0;x<SZ;x++){ if(W[x]!=255){ W[x]-=mn; if(W[x]>mx) mx=W[x]; } else ninf++; }
    base+=mn; if(mx>120){ fprintf(stderr,"spread too large\n"); return 2; }
    std::swap(V,W);
    int best=255; for(int i=0;i<R;i++){ u8 v=V[(size_t)i*N+rho0[reps[i]]]; if(v<best) best=v; }
    uint64_t h=1469598103934665603ULL; for(size_t x=0;x<SZ;x++){ h^=V[x]; h*=1099511628211ULL; }
    printf("t=%d gamma=%ld base=%ld spread=%d ninf=%ld hash=%016lx",t,best==255?-1:base+best,base,mx,ninf,(unsigned long)h);
    for(int p=1;p<=RING&&p<t;p++){ u8*O=ring[(t-p)%RING]; if(O && memcmp(O,V,SZ)==0) printf(" PERIODIC(p=%d,c=%ld)",p,base-rbase[(t-p)%RING]); }
    printf("\n"); fflush(stdout);
    if(RING>0){ int idx=t%RING; if(!ring[idx]) ring[idx]=(u8*)malloc(SZ); memcpy(ring[idx],V,SZ); rbase[idx]=base; }
  }
  return 0;
}
