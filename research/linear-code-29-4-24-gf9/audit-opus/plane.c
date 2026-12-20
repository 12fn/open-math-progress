/* Independent audit search (Opus referee).
   Claim checked: no set T of TARGET(=28) points in PG(2,9) with <= CAP(=4) points on every line has >= 5 empty lines.
   (Hand-checked counting in proof.md s.7: f>0 => f>=5.)  Hence every such 28-set has no empty line, i.e. is a unital.
   Normalisation (independent of the authors' case split), working with line normal vectors n (line = {p : n.p = 0}):
     Type F: no three of the five empty lines concurrent -> n1..n4 = (100),(010),(001),(111) (PGL transitive on frames),
             n5 = every other normal.
     Type C: three concurrent -> n1,n2,n3 = (100),(010),(110) (all through (0:0:1)).
             n4 also through (0:0:1): n4 = (a,1,0), a not in {0,1}; n5 every other normal.
             n4 not through (0:0:1): dual translations fixing the dual line n_3=0 pointwise are transitive on the rest -> n4=(001);
             n5 every other normal.
   Search: bitset DFS over the remaining points, pruning by sum over the lines of a pencil of min(room, free points),
   minimised over every pencil centred at a removed point. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
static int addt[9][9],mult[9][9];
static int P[91][3],NP=0; static int inc[91][91]; static int ptl[91][10];
static int TARGET,CAP; static int SH=0,NSH=1,GC=0,MAXC=1<<30;
#define SKIP() (((GC++)%NSH)!=SH || GC>MAXC)
static long long nodes,sols,printed;
static int ge(int a,int b){return a+3*b;}
static int conc(int a,int b,int c);
static int dot(const int*u,const int*v){int s=0;for(int k=0;k<3;k++)s=addt[s][mult[u[k]][v[k]]];return s;}
static int idx3(int a,int b,int c){int v[3]={a,b,c};int lead=0;for(int k=0;k<3;k++)if(v[k]){lead=v[k];break;}
  int inv=-1;for(int t=1;t<9;t++)if(mult[lead][t]==1)inv=t; for(int k=0;k<3;k++)v[k]=mult[v[k]][inv];
  for(int p=0;p<NP;p++)if(P[p][0]==v[0]&&P[p][1]==v[1]&&P[p][2]==v[2])return p; printf("idx3 fail\n");exit(1);}
/* per-case compact data */
static int n, gp[64]; static u64 lm[91]; /* line masks over compact points */
static int plines[64][10]; static int ncent, cent[91][10]; /* pencils: 10 line ids */
static int cnt[91]; static int lastcap; static int noprune=0; static int chosen[64];
static void check_solution(int ns){int c[91]={0};for(int i=0;i<ns;i++)for(int k=0;k<10;k++)c[ptl[gp[chosen[i]]][k]]++;
  int mx=0,e=0;for(int l=0;l<91;l++){if(c[l]>mx)mx=c[l];if(!c[l])e++;}
  if(mx>CAP||ns!=TARGET){printf("BAD SOLUTION\n");exit(1);}
  if(printed++<3 && TARGET>=20)printf("  solution verified: %d points, max line %d, empty lines %d\n",ns,mx,e);}
static void dfs(int i,u64 freem,int ns){
  nodes++;
  if(ns==TARGET){sols++;check_solution(ns);return;}
  freem &= ~((i>=64)?~0ULL:((1ULL<<i)-1));
  if(!freem)return;
  if(!noprune)for(int c=0;c<ncent;c++){int b=ns;for(int k=0;k<10;k++){int l=cent[c][k];int room=CAP-cnt[l];if(room<=0)continue;
      int a=__builtin_popcountll(freem&lm[l]);b+=a<room?a:room;} if(b<TARGET)return;}
  int p=__builtin_ctzll(freem);
  /* include p */
  u64 f2=freem&~(1ULL<<p);
  for(int k=0;k<10;k++){int l=plines[p][k];if(++cnt[l]==CAP)f2&=~lm[l];}
  chosen[ns]=p; dfs(p+1,f2,ns+1);
  for(int k=0;k<10;k++)cnt[plines[p][k]]--;
  /* exclude p */
  dfs(p+1,freem&~(1ULL<<p),ns);
}
static int NLINES=5;
static long long runcase(const int*L){
  int rem[91]={0};for(int p=0;p<91;p++)for(int j=0;j<NLINES;j++)if(inc[p][L[j]])rem[p]=1;
  /* order points row by row along the removed-centre pencil of least capacity (tightest) */
  int best=-1,bcap=1<<30;for(int c=0;c<91;c++)if(rem[c]){int cap=0;for(int k=0;k<10;k++){int l=ptl[c][k],sz=0;for(int p=0;p<91;p++)if(inc[p][l]&&!rem[p])sz++;cap+=sz<CAP?sz:CAP;}if(cap<bcap){bcap=cap;best=c;}}
  lastcap=bcap;
  n=0;int comp[91];for(int p=0;p<91;p++)comp[p]=-1;
  for(int k=0;k<10;k++){int l=ptl[best][k];for(int p=0;p<91;p++)if(inc[p][l]&&!rem[p]){if(n>=64){printf(">64\n");exit(1);}comp[p]=n;gp[n++]=p;}}
  {int tot=0;for(int p=0;p<91;p++)tot+=!rem[p];if(tot!=n){printf("order cover\n");exit(1);}}
  for(int l=0;l<91;l++){lm[l]=0;for(int p=0;p<91;p++)if(inc[p][l]&&comp[p]>=0)lm[l]|=1ULL<<comp[p];}
  for(int q=0;q<n;q++)for(int k=0;k<10;k++)plines[q][k]=ptl[gp[q]][k];
  ncent=0;for(int p=0;p<91;p++)if(rem[p]){u64 u=0;for(int k=0;k<10;k++){cent[ncent][k]=ptl[p][k];
      if(u&lm[ptl[p][k]]){printf("pencil overlap\n");exit(1);}u|=lm[ptl[p][k]];}
    if(u!=((n==64)?~0ULL:((1ULL<<n)-1))){printf("pencil cover\n");exit(1);} ncent++;}
  memset(cnt,0,sizeof cnt); long long s0=sols; dfs(0,(n==64)?~0ULL:((1ULL<<n)-1),0); return sols-s0;}
int main(int argc,char**argv){
  TARGET=atoi(argv[1]);CAP=atoi(argv[2]);setvbuf(stdout,NULL,_IOLBF,0);noprune=getenv("NOPRUNE")!=NULL;if(argc>4){SH=atoi(argv[3]);NSH=atoi(argv[4]);}if(argc>5)MAXC=atoi(argv[5]);
  for(int x=0;x<9;x++)for(int y=0;y<9;y++){int a=x%3,b=x/3,c=y%3,d=y/3;
    addt[x][y]=ge((a+c)%3,(b+d)%3); mult[x][y]=ge(((a*c-b*d)%3+3)%3,(a*d+b*c)%3);}
  /* field sanity: every nonzero has inverse, i^2=-1, (2+i) generates order 8 */
  for(int x=1;x<9;x++){int ok=0;for(int y=1;y<9;y++)if(mult[x][y]==1)ok=1;if(!ok){printf("field\n");return 1;}}
  { int g=ge(2,1),t=g,o=1; while(t!=1){t=mult[t][g];o++;} if(o!=8||mult[3][3]!=2){printf("field2\n");return 1;} }
  for(int a=0;a<9;a++)for(int b=0;b<9;b++)for(int c=0;c<9;c++){int v[3]={a,b,c};int lead=0;for(int k=0;k<3;k++)if(v[k]){lead=v[k];break;}
    if(lead==1){P[NP][0]=a;P[NP][1]=b;P[NP][2]=c;NP++;}}
  for(int p=0;p<91;p++)for(int l=0;l<91;l++)inc[p][l]=dot(P[p],P[l])==0;
  for(int p=0;p<91;p++){int k=0;for(int l=0;l<91;l++)if(inc[p][l])ptl[p][k++]=l;if(k!=10)return 1;}
  for(int a=0;a<91;a++)for(int b=a+1;b<91;b++){int c=0;for(int l=0;l<91;l++)c+=inc[a][l]&&inc[b][l];if(c!=1){printf("plane\n");return 1;}}
  int e1=idx3(1,0,0),e2=idx3(0,1,0),e3=idx3(0,0,1),j=idx3(1,1,1),e12=idx3(1,1,0);
  long long tn=0,ts=0;int nc=0;
  /* Type F6: the five lines are in general position (otherwise the set has a concurrent triple: type C).
     By proof.md s.7 (hand-checked: f=5 with no three empty lines concurrent is impossible) there is a 6th empty line y;
     take every y keeping all six in general position (else again type C). */
  {long long s=0,nd=0;int c=0;NLINES=6;
   for(int x=0;x<91;x++){if(x==e1||x==e2||x==e3||x==j)continue;int L5[5]={e1,e2,e3,j,x};int gp5=1;
     for(int a=0;a<5;a++)for(int b=a+1;b<5;b++)for(int d=b+1;d<5;d++)if(conc(L5[a],L5[b],L5[d]))gp5=0;
     if(!gp5)continue;
     for(int y=x+1;y<91;y++){int dup=0,ok=1; /* {x,y} unordered: symmetric roles */for(int a=0;a<5;a++)if(y==L5[a])dup=1;if(dup)continue;
       for(int a=0;a<5;a++)for(int b=a+1;b<5;b++)if(conc(L5[a],L5[b],y))ok=0; if(!ok)continue;
       if(SKIP())continue;int L[6]={e1,e2,e3,j,x,y};nodes=0;s+=runcase(L);nd+=nodes;c++;
       if(getenv("VERB"))printf("F6 x=%d y=%d n=%d cap=%d nodes=%lld\n",x,y,n,lastcap,nodes);}}
   NLINES=5;
   printf("type F6: %d configs, %lld nodes, %lld solutions\n",c,nd,s);tn+=nd;ts+=s;nc+=c;}
  /* Type C, n4 through (0:0:1) */
  {long long s=0,nd=0;int c=0;for(int a=0;a<9;a++){int n4=idx3(a,1,0);if(n4==e2||n4==e12)continue; /* (0,1,0),(1,1,0) */
     for(int x=0;x<91;x++){if(x==e1||x==e2||x==e12||x==n4)continue;if(SKIP())continue;int L[5]={e1,e2,e12,n4,x};nodes=0;s+=runcase(L);nd+=nodes;c++;}}
   printf("type C4 (four concurrent): %d configs, %lld nodes, %lld solutions\n",c,nd,s);tn+=nd;ts+=s;nc+=c;}
  /* Type C, n4 = (0,0,1) */
  {long long s=0,nd=0;int c=0;for(int x=0;x<91;x++){if(x==e1||x==e2||x==e12||x==e3)continue;if(SKIP())continue;int L[5]={e1,e2,e12,e3,x};nodes=0;s+=runcase(L);nd+=nodes;c++;if(getenv("VERB"))printf("C3 x=%d n=%d cap=%d nodes=%lld\n",x,n,lastcap,nodes);}
   printf("type C3: %d configs, %lld nodes, %lld solutions\n",c,nd,s);tn+=nd;ts+=s;nc+=c;}
  printf("TOTAL target=%d cap=%d: %d configurations, %lld nodes, %lld solutions\n",TARGET,CAP,nc,tn,ts);
  return 0;}

static int conc(int a,int b,int c){for(int p=0;p<91;p++)if(inc[p][a]&&inc[p][b]&&inc[p][c])return 1;return 0;}
