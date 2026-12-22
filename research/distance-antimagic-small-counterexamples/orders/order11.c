/* All graphs of order n<=10 up to isomorphism (own generator: add a vertex of maximum degree, canonical form by refinement +
   individualisation, hash set); for every graph without two equal open neighbourhoods look for a distance antimagic labeling
   (random start + swaps, then exact backtracking if that fails). Every labeling found is re-checked directly.
   The counts of graphs are compared by hand with the known 1,2,4,11,34,156,1044,12346,274668,12005168. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64; typedef unsigned short us;
static int n; static u64 best; static int have; static us A[10];
static inline int pc(unsigned x){return __builtin_popcount(x);}
static u64 code(const int*p){ /* p[i]=vertex at position i */
  int pos[10]; for(int i=0;i<n;i++)pos[p[i]]=i; u64 c=0;
  for(int i=1;i<n;i++){unsigned row=0; for(unsigned t=A[p[i]];t;t&=t-1){int q=pos[__builtin_ctz(t)]; if(q<i)row|=1u<<q;} c=(c<<i)|row;} return c;}
/* cells: ordered partition as array of masks */
static int refine(us*c,int k){
  int again=1; while(again&&k<n){again=0;
    for(int i=0;i<k&&!again;i++) if(pc(c[i])>1) for(int j=0;j<k&&!again;j++){
      unsigned byd[11]={0}; unsigned dm=0; for(unsigned t=c[i];t;t&=t-1){int v=__builtin_ctz(t);int d=pc(A[v]&c[j]);byd[d]|=1u<<v;dm|=1u<<d;}
      if(pc(dm)>1){int q=pc(dm); for(int x=k-1;x>i;x--)c[x+q-1]=c[x]; int y=i; for(unsigned t=dm;t;t&=t-1)c[y++]=byd[__builtin_ctz(t)]; k+=q-1; again=1;}
    }}
  return k;}
static void canon(us*c,int k){
  k=refine(c,k);
  if(k==n){int p[10];for(int i=0;i<n;i++)p[i]=__builtin_ctz(c[i]);u64 x=code(p);if(!have||x>best){best=x;have=1;}return;}
  int i=0,bi=-1; for(;i<k;i++)if(pc(c[i])>1&&(bi<0||pc(c[i])<pc(c[bi])))bi=i;
  unsigned done=0; for(unsigned t=c[bi];t;t&=t-1){int v=__builtin_ctz(t),tw=0;
    for(unsigned s=done;s;s&=s-1){int w=__builtin_ctz(s); unsigned m=~((1u<<v)|(1u<<w)); if((A[v]&m)==(A[w]&m)){tw=1;break;}} if(tw)continue; done|=1u<<v;
    us d[10]; for(int x=0;x<bi;x++)d[x]=c[x]; d[bi]=1u<<v; d[bi+1]=c[bi]&~(1u<<v); for(int x=bi+1;x<k;x++)d[x+1]=c[x]; canon(d,k+1);}
}
static u64 *tab; static u64 cap,cnt; static int ins(u64 x){u64 h=(x*0x9E3779B97F4A7C15ULL)>>20; for(h&=cap-1;tab[h]!=~0ULL;h=(h+1)&(cap-1))if(tab[h]==x)return 0; tab[h]=x;cnt++;return 1;}
static void decode(u64 c,int m,us*B){for(int i=0;i<m;i++)B[i]=0; for(int i=m-1;i>=1;i--){unsigned row=c&((1u<<i)-1); c>>=i; for(unsigned t=row;t;t&=t-1){int j=__builtin_ctz(t);B[i]|=1u<<j;B[j]|=1u<<i;}}}
static u64 rs=88172645463325252ULL; static inline unsigned rnd(void){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs>>33;}
static us G[12]; static int lab[12];
static int coll(void){int w[12],c=0; for(int v=0;v<n;v++){w[v]=0;for(unsigned t=G[v];t;t&=t-1)w[v]+=lab[__builtin_ctz(t)];} for(int i=0;i<n;i++)for(int j=0;j<i;j++)c+=w[i]==w[j]; return c;}
static int bt(int i,unsigned used){if(i==n)return coll()==0; for(int x=1;x<=n;x++)if(!(used>>x&1)){lab[i]=x;if(bt(i+1,used|1u<<x))return 1;}return 0;}
static u64 exact;
static int label(void){ for(int tr=0;tr<300;tr++){for(int i=0;i<n;i++)lab[i]=i+1; for(int i=n-1;i>0;i--){int j=rnd()%(i+1),t=lab[i];lab[i]=lab[j];lab[j]=t;}
    int c=coll(); for(int s=0;c&&s<60;s++){int i=rnd()%n,j=rnd()%n;if(i==j)continue;int t=lab[i];lab[i]=lab[j];lab[j]=t;int d=coll();if(d<=c)c=d;else{t=lab[i];lab[i]=lab[j];lab[j]=t;}} if(!c)return 1;}
  exact++; return bt(0,0);}
int main(int ac,char**av){ /* order 11: every graph of order 11 has a vertex v of maximum degree; G-v is one of the 12005168 graphs of order 10.
   All one-vertex extensions with that degree condition are tested WITHOUT removing isomorphic copies. */
  u64*cur=malloc(8);cur[0]=0;u64 nc=1;
  for(n=2;n<=10;n++){ cap=1ULL<<(n<=8?16:n==9?20:25); tab=malloc(cap*8); memset(tab,255,cap*8);cnt=0; us B[12];
      for(u64 g=0;g<nc;g++){decode(cur[g],n-1,B); int dg[12],mx=0;for(int i=0;i<n-1;i++){dg[i]=pc(B[i]);if(dg[i]>mx)mx=dg[i];}
        for(unsigned s=0;s<(1u<<(n-1));s++){int d=pc(s);if(d<mx)continue;int ok=1;for(unsigned t=s;t;t&=t-1)if(dg[__builtin_ctz(t)]+1>d){ok=0;break;}if(!ok)continue;
          for(int i=0;i<n-1;i++)A[i]=B[i]|((s>>i&1)<<(n-1)); A[n-1]=s; have=0; us c[10];c[0]=(1u<<n)-1;canon(c,1);ins(best);}}
      free(cur);cur=malloc((cnt+1)*8);nc=0;for(u64 h=0;h<cap;h++)if(tab[h]!=~0ULL)cur[nc++]=tab[h]; free(tab);}
  printf("parents of order 10: %llu\n",nc);fflush(stdout);
  n=11; u64 cand=0,tf=0,am=0; us B[12];
  for(u64 g=0;g<nc;g++){decode(cur[g],10,B); int dg[12],mx=0;for(int i=0;i<10;i++){dg[i]=pc(B[i]);if(dg[i]>mx)mx=dg[i];}
    for(unsigned s=0;s<1024;s++){int d=pc(s);if(d<mx)continue;int ok=1;for(unsigned t=s;t;t&=t-1)if(dg[__builtin_ctz(t)]+1>d){ok=0;break;}if(!ok)continue; cand++;
      for(int i=0;i<10;i++)G[i]=B[i]|((s>>i&1)<<10); G[10]=s; int tw=0;for(int i=0;i<11&&!tw;i++)for(int j=0;j<i;j++)if(G[i]==G[j]){tw=1;break;} if(tw)continue; tf++;
      if(label()&&coll()==0)am++; else {printf("COUNTEREXAMPLE n=11:");for(int i=0;i<n;i++)printf(" %x",G[i]);puts("");}}
    if(g%1000000==0){fprintf(stderr,"%llu %llu %llu\n",g,cand,am);}}
  printf("n=11 extensions tested=%llu with distinct open neighbourhoods=%llu distance-antimagic=%llu exact-search-needed=%llu\n",cand,tf,am,exact);}
