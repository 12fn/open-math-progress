// Chunk sequences with full names, only the three rules of the paper (no 5-antipower, <=A equal, <=B of period two).
// The two flanks grow in turn; at each state the shorter-or-equal left flank may be declared finished, then only the right grows (L<=R).
// c A n     constant mark of length A, B=2A+1
// Append t for flanks in turn, s to stop at the first survivor.
// a B H n T alternating mark; a branch is dropped once a side shows a stretch of >=T; survivors are counterexamples to T
#include <cstdio>
#include <cstdlib>
int a[600],A,B,n,H,T,s0,s1; bool alt; long long nodes,surv; long long lim=6000000000LL;
bool bad(int e,int d,int L){ // new letter at e, inside is e+d, e+2d...
  int t=1; while(t<L&&a[e+d*t]==a[e])t++; if(t>A)return true;
  t=2; while(t<L&&a[e+d*t]==a[e+d*(t-2)])t++; if(t>B&&L>B)return true;
  for(int b=1;5*b<=L;b++){ bool eq=false;
    for(int i=0;i<4&&!eq;i++)for(int j=i+1;j<5&&!eq;j++){int t=0;while(t<b&&a[e+d*(i*b+t)]==a[e+d*(j*b+t)])t++;eq=t==b;}
    if(!eq)return true; }
  return false; }
int str(int x,int d,int end){ if((end-x)*d<=0||a[x]>1)return 0; int t=1; while(x+d*t!=end&&a[x+d*t]<2&&a[x+d*t]!=a[x+d*(t-1)])t++; return t; }
bool done(int lo,int hi){ return alt&&(str(s1,1,hi)>=T||str(s1+1,1,hi)>=T||str(s0-1,-1,lo-1)>=T||str(s0-2,-1,lo-1)>=T); }
int ex; bool stopfirst;
void rec(int lo,int hi,int fr,bool closed){
  if(++nodes>lim){puts("LIMIT");exit(3);}
  if(done(lo,hi))return;
  if(hi-lo==n){surv++; if(ex<1&&alt){ex++;printf("   e.g. L=%d:",s0-lo);for(int i=lo;i<hi;i++)printf(" %d",a[i]);puts("");}return;}
  int l=s0-lo,r=hi-s1;
  if(!closed&&l<r){ // left turn; (the finished case is started below when l==r)
    for(int c=0;c<=fr;c++){ if(alt&&l==0&&c==1-a[s0])continue; a[lo-1]=c; if(!bad(lo-1,1,hi-lo+1))rec(lo-1,hi,fr+(c==fr),false);} return; }
  // l==r or closed: right turn. When l==r the left end may be declared finished here.
  for(int c=0;c<=fr;c++){ if(alt&&r==0&&c==1-a[s1-1])continue; a[hi]=c; if(!bad(hi,-1,hi-lo+1)){ rec(lo,hi+1,fr+(c==fr),true); if(!closed&&hi+1-lo<n)rec(lo,hi+1,fr+(c==fr),false);} } }
// Default order: left flank first; once it is at least half of the free length, also grow the right flank to the end (L>=R).
void right(int lo,int hi,int fr){ if(++nodes>lim){puts("LIMIT");exit(3);} if(done(lo,hi))return;
  if(hi-lo==n){surv++; if(ex<1&&alt){ex++;printf("   e.g. L=%d:",s0-lo);for(int i=lo;i<hi;i++)printf(" %d",a[i]);puts("");} if(alt&&stopfirst)throw 1; return;}
  for(int c=0;c<=fr;c++){ if(alt&&hi==s1&&c==1-a[s1-1])continue; a[hi]=c; if(!bad(hi,-1,hi-lo+1))right(lo,hi+1,fr+(c==fr)); } }
void left(int lo,int fr){ if(++nodes>lim){puts("LIMIT");exit(3);} if(done(lo,s1))return;
  int l=s0-lo; if(2*l>=n-H)right(lo,s1,fr); if(l==n-H)return;
  for(int c=0;c<=fr;c++){ if(alt&&l==0&&c==1-a[s0])continue; a[lo-1]=c; if(!bad(lo-1,1,s1-lo+1))left(lo-1,fr+(c==fr)); } }
int main(int c,char**v){ s0=250; alt=v[1][0]=='a';
  if(!alt){A=atoi(v[2]);B=2*A+1;n=atoi(v[3]);H=A;} else {B=atoi(v[2]);A=B/2;H=atoi(v[3]);n=atoi(v[4]);T=atoi(v[5]);}
  s1=s0+H; for(int i=0;i<H;i++)a[s0+i]=alt?i%2:0; bool turns=c>(alt?6:4)&&v[c-1][0]=='t'; stopfirst=c>6&&v[c-1][0]=='s';
  try{ if(turns)rec(s0,s1,alt?2:1,false); else left(s0,alt?2:1); }catch(int){}
  if(alt)printf("alt B=%d H=%d n=%d T=%d nodes=%lld survivors=%lld\n",B,H,n,T,nodes,surv); else printf("const A=%d n=%d nodes=%lld survivors=%lld\n",A,n,nodes,surv); }
