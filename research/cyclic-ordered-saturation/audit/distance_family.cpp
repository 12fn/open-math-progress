// Written by the referee.
#include "copies.hpp"
int main(){ // the pattern, then the hosts of PROOF.md, Section 2
  VI t=word({1,1,0}); int e[5][2]={{0,4},{1,2},{3,8},{5,6},{7,9}}; for(auto&x:e)assert(t[x[0]]==x[1]); assert(t.size()==10);
  puts("target word OK");
  for(int a=1;a<=4;a++){ VI p=word({a,a,0}); int L=2*a+3,C=3*L-5; assert((int)p.size()==2*L);
    for(int extra=0;extra<=(a<=2?6:3);extra++){ int n=C+extra; Host h(n); for(int u=0;u<C;u++)for(int v=u+1;v<C;v++){int d=min(v-u,C-v+u);if(d==1||d>=L-2)h.add(u,v);}
      if(n<(int)p.size())continue;
      string s=sat(h,p,true); printf("G(%d,%d,0) core %d n=%d edges %d: %s\n",a,a,C,n,h.m(),s.empty()?"SATURATED":s.c_str()); 
      // reflected pattern on the same (dihedrally symmetric up to gap) core
      if(a<=2){string s2=sat(h,refl(p),true);printf("   reflected: %s\n",s2.empty()?"SATURATED":s2.c_str());} fflush(stdout);} }
}
