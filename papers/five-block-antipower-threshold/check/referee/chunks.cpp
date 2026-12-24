// Referee: independent chunk search with full chunk identities (no projection).
// mode c A N        : constant mark 0^A, caps A and 2A+1, length N
// mode a B H N T    : mark = alternating pure chunks (0,1) of length H, caps floor(B/2),B, length N;
//                     a branch is dropped as "certified" when a side shows >=T alternating pure chunks
//                     beginning at its first or second unmarked chunk. Survivors = counterexamples.
// This program uses four restrictions that the paper does not need. They hold for the same reason as the caps: the primitive
// root of five copies of a word of at most four chunks has length 1 or 2. So (1) no chunk word of length 3 or 4 that is not
// itself a repetition occurs five times in a row, (2) an alternating chunk does not occur five times in a row, and (3) if one
// of the two alternating chunks takes part in ten chunks of period two, then the other one is its partner.
#include <cstdio>
#include <cstdlib>
#include <cstring>
typedef unsigned long long u64;
static int a[1000],N,A,B,T,s0,s1; static bool alt; static u64 nodes,surv,cert; static int ex; static u64 lim;
// dir=+1: new letter at index e, word extends towards e-1,...  ; generic accessor x(i)=letter i steps inward
static bool ok(int e,int dir,int L){
  auto x=[&](int i){return a[e-dir*i];};
  auto run=[&](int p){int t=0;while(p+t<L&&x(t)==x(t+p))t++;return t+p;}; // length of maximal period-p stretch at this end
  if(L>1&&run(1)>A)return false;
  if(L>2&&run(2)>B)return false;
  if(L>=15&&run(3)>=15&&!(x(0)==x(1)&&x(1)==x(2)))return false;
  if(L>=20&&run(4)>=20&&!(x(0)==x(2)&&x(1)==x(3)))return false;
  if(alt){ if(L>=5&&x(0)<2&&run(1)>=5)return false;
    if(L>=10&&run(2)>=10&&(x(0)<2||x(1)<2)&&!(x(0)<2&&x(1)<2&&x(0)!=x(1)))return false; }
  for(int b=1;5*b<=L;b++){bool eq=false;
    for(int i=0;i<5&&!eq;i++)for(int j=i+1;j<5&&!eq;j++){bool s=true;for(int t=0;t<b;t++)if(x(i*b+t)!=x(j*b+t)){s=false;break;}eq=s;}
    if(!eq)return false;}
  return true;}
static int stretch(int first,int dir,int len){ // alternating pure stretch starting at first
  if(len<=0||a[first]>=2)return 0; int t=1; while(t<len&&a[first+dir*t]<2&&a[first+dir*t]!=a[first+dir*(t-1)])t++; return t;}
// Longer flank first: the mark is symmetric under reversal (with the swap 0<->1 when H is even), so right >= left wlog.
static bool dropped(int lo,int hi){ if(!alt)return false;
  if(stretch(s1,1,hi-s1)>=T||stretch(s1+1,1,hi-s1-1)>=T||stretch(s0-1,-1,s0-lo)>=T||stretch(s0-2,-1,s0-lo-1)>=T){cert++;return true;} return false;}
static u64 maxl;
static void recL(int lo,int hi,int fresh){ nodes++; if(dropped(lo,hi))return;
  if((u64)(hi-lo)>maxl)maxl=hi-lo;
  if(hi-lo==N){surv++; if(ex<3){ex++;printf("  survivor mark@%d:",s0-lo);for(int i=lo;i<hi;i++)printf(" %d",a[i]);puts("");}return;}
  for(int c=0;c<=fresh;c++){ if(alt&&lo==s0&&c==1-a[s0])continue; a[lo-1]=c; if(ok(lo-1,-1,hi-lo+1))recL(lo-1,hi,fresh+(c==fresh));} }
static void recR(int hi,int fresh){ nodes++; if(lim&&nodes>lim){puts("LIMIT");exit(2);}
  if(dropped(s0,hi))return;
  int r=hi-s1,l=N-(hi-s0); if(r>=l)recL(s0,hi,fresh); if(!l)return;
  for(int c=0;c<=fresh;c++){ if(alt&&hi==s1&&c==1-a[s1-1])continue; a[hi]=c; if(ok(hi,1,hi+1-s0))recR(hi+1,fresh+(c==fresh));} }
int main(int c,char**v){ s0=500; if(v[1][0]=='c'){alt=false;A=atoi(v[2]);B=2*A+1;N=atoi(v[3]);if(c>4)B=atoi(v[4]);s1=s0+A;for(int i=s0;i<s1;i++)a[i]=0;recR(s1,1);
   printf("const A=%d B=%d N=%d nodes=%llu survivors=%llu longest-with-both-flanks=%llu\n",A,B,N,nodes,surv,maxl);}
 else{alt=true;B=atoi(v[2]);A=B/2;int H=atoi(v[3]);N=atoi(v[4]);T=atoi(v[5]);if(c>6)lim=atoll(v[6]);s1=s0+H;for(int i=0;i<H;i++)a[s0+i]=i&1;recR(s1,2);
   printf("alt B=%d H=%d N=%d T=%d nodes=%llu certified=%llu survivors=%llu\n",B,H,N,T,nodes,cert,surv);}
}
