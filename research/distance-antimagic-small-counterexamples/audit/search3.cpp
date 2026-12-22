// Referee's exhaustive search for weak Sidon sets: n elements, span exactly L, for L=Lmin..Lmax.
// Order: OUTSIDE-IN (0, L, then second smallest, second largest, ...). a_2-a_1 < a_n-a_{n-1} by reflection (equal is impossible, n>=4).
// Pruning (no table of smaller optimal lengths at all):
//  P1 number of free candidates between the two inner ends >= number still to place
//  P2 for an existing pair sum s, x and s-x cannot both be added: free candidates minus conflicting couples >= still to place
//  P3 the r+1 inner gaps: any difference value occurs at most twice, and must not be... (only the trivial 1+1+2+2+.. bound)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
typedef unsigned __int128 u;
static int n,L; static unsigned long long nodes,leaves; static int st[32]; static int sol[32]; static long found; static int mode;
static inline int pc(u x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
static inline int ctz(u x){uint64_t l=(uint64_t)x; return l?__builtin_ctzll(l):64+__builtin_ctzll((uint64_t)(x>>64));}
static inline int top(u x){uint64_t h=(uint64_t)(x>>64); return h?127-__builtin_clzll(h):63-__builtin_clzll((uint64_t)x);}
static inline uint64_t br(uint64_t x){x=__builtin_bswap64(x);x=((x>>4)&0x0f0f0f0f0f0f0f0fULL)|((x&0x0f0f0f0f0f0f0f0fULL)<<4);
 x=((x>>2)&0x3333333333333333ULL)|((x&0x3333333333333333ULL)<<2);return ((x>>1)&0x5555555555555555ULL)|((x&0x5555555555555555ULL)<<1);}
static inline u rev(u x){return ((u)br((uint64_t)x)<<64)|br((uint64_t)(x>>64));}
struct S{u A,RA,D,RD,S0,S1,C;}; // set, reversed set, differences, reversed, sums(0..127),(128..255), free candidates
static inline u shl(u x,int k){return k>=128?0:x<<k;}
static inline void add(const S&s,S&t,int p){
 // forbidden: p+d, p-d (d old difference), s-p (s old sum), p
 u f=(s.D<<p)|(s.RD>>(127-p)); u sp = p? ((s.S0>>p)|(s.S1<<(128-p))):s.S0; f|=sp|((u)1<<p);
 t.C=s.C&~f;
 t.D=s.D|(s.A>>p)|(s.RA>>(127-p)); t.RD=s.RD|(s.RA<<p)|(s.A<<(127-p));
 t.S0=s.S0|(s.A<<p); t.S1=s.S1|(p?s.A>>(128-p):0);
 t.A=s.A|((u)1<<p); t.RA=s.RA|((u)1<<(127-p));
}
static int g1; 
static int rem_sums[2];
static bool verify(int*a,int k){static bool q[512];memset(q,0,sizeof q);for(int i=0;i<k;i++)for(int j=0;j<i;j++){int s=a[i]+a[j];if(a[i]==a[j]||q[s])return false;q[s]=1;}return true;}
static void rec(const S&s,int k,int r,int lo,int hi,int side){
 // k placed, r remaining, all strictly between lo and hi; side 0: next smallest, 1: next largest
 nodes++;
 u w=(((u)1<<hi)-1)&~((((u)1<<lo)<<1)-1); u c=s.C&w;
 if(r==0){leaves++; if(!verify(st,k)){printf("BUG\n");exit(1);} if(!found){memcpy(sol,st,sizeof st);} found++; return;}
 int pcn=pc(c); if(pcn<r) return;
 if(r>=2){ if(mode&1){ u R=rev(c); // couples summing to s: x and s-x ; bit y of (R>>(127-s)) (or << ) = c at s-y
   int sums[2]={L, lo+hi};
   for(int q=0;q<2;q++){int ss=sums[q]; u m= ss<=127? R>>(127-ss) : shl(R,ss-127); u both=c&m; int cp=pc(both); if(ss%2==0&&ss/2<128&&((both>>(ss/2))&1))cp--; 
     if(pcn-cp/2<r) return;}
 } }
 if(r==1){ // any candidate works
   while(c){int p=ctz(c);c&=c-1; st[k]=p; nodes++;leaves++; if(!verify(st,k+1)){printf("BUG1\n");exit(1);} if(!found)memcpy(sol,st,sizeof st); found++;} return;}
 S t;
 if(side==0){ // next smallest; it is the minimum of remaining, so later c > p
   while(c){int p=ctz(c); if(k==2 && 2*p>=L && 0) break; st[k]=p; if(k==2)g1=p; add(s,t,p); rec(t,k+1,r-1,p,hi,1); c&=c-1; if(pc(c)<r) break;}
 } else {
   while(c){int p=top(c); if(!(k==3 && L-p<=g1)){ st[k]=p; add(s,t,p); rec(t,k+1,r-1,lo,p,0);} c&=~((u)1<<p); if(pc(c)<r) break;}
 }
}
int main(int c,char**v){ n=atoi(v[1]); int a=atoi(v[2]),b=atoi(v[3]); mode=c>4?atoi(v[4]):1; setvbuf(stdout,0,_IOLBF,0);
 unsigned long long tot=0;
 for(L=a;L<=b;L++){ if(n<4||L>125)return 2; nodes=leaves=0;found=0; S s; s.A=1;s.RA=(u)1<<127;s.D=s.RD=0;s.S0=s.S1=0; s.C=(((u)1<<L)<<1)-1; s.C&=~(u)1; S t; add(s,t,L); st[0]=0;st[1]=L;
  rec(t,2,n-2,0,L,0); tot+=nodes; printf("n=%d L=%d nodes=%llu solutions(up to reflection)=%ld",n,L,nodes,found); if(found){printf(" e.g.");for(int i=0;i<n;i++)printf(" %d",sol[i]);} printf("\n");}
 printf("total nodes %llu\n",tot);
}
