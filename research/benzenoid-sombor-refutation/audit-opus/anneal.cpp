// Try to break (4) at sizes beyond enumeration: anneal on slack C(s)-h-T(b) with add/remove moves on hole-free polyhexes.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <random>
#include <cmath>
using namespace std;const int W=70;int off[6]={1,W,W-1,-1,-W,1-W};unsigned char o[W*W];mt19937_64 R(7);
int T(int j){int q=j/6,r=j%6;return 3*q*(q+1)+r*(q+1);}int C(int s){return (s*s+3)/12;}
int mask(int v){int m=0;for(int d=0;d<6;d++)m|=o[v+off[d]]<<d;return m;}
int bc(int v){int m=mask(v),b=0;for(int d=0;d<6;d++)b+=(m>>d&1)&&!(m>>((d+1)%6)&1)&&(m>>((d+2)%6)&1);return b;}
int loc(int v){int b=o[v]?bc(v):0;for(int d=0;d<6;d++)if(o[v+off[d]])b+=bc(v+off[d]);return b;}
int main(int ac,char**av){long steps=atol(av[1]);int worst=1<<30;double U=1.0/R.max();
 for(int run=0;run<60;run++){for(auto&x:o)x=0;int c=35*W+35;o[c]=1;int h=1,s=3,b=0;int target=20+run*8;double beta=0.3;int best=1<<30,bh=0,bs=0,bb=0,ce=0;
  for(long t=0;t<steps;t++){beta=0.2+3.0*t/steps;int x=5+R()%60,y=5+R()%60,v=y*W+x;int m=mask(v);if(!m||m==63)continue;int tr=0;for(int d=0;d<6;d++)tr+=(m>>d&1)&&!(m>>((d+1)%6)&1);if(tr!=1)continue;
   if(o[v]&&h==1)continue;int k=__builtin_popcount(m);int b0=loc(v);o[v]^=1;int sg=o[v]?1:-1;int b1=loc(v);int nh=h+sg,ns=s+sg*(3-k),nb=b+b1-b0;
   double pen=0.15; auto sc=[&](int h,int s,int b){return (C(s)-h-T(b))+pen*abs(h-target);};
   double dE=sc(nh,ns,nb)-sc(h,s,b);if(dE<=0||R()*U<exp(-beta*dE)){h=nh;s=ns;b=nb;int sl=C(s)-h-T(b);if(h>7&&b>=8&&sl<best){best=sl;bh=h;bs=s;bb=b;}}else o[v]^=1;}
  if(best<worst)worst=best;if(run%6==0)printf("target %d best slack %d at h=%d s=%d b=%d\n",target,best,bh,bs,bb);}
 printf("worst slack over all runs (b>=8): %d\n",worst);}
