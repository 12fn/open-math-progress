// q+sigma<=1 <=> x/q >= sigma/q ; worst case x=xl, sigma/q=2/n+sm. rigorous in interval arithmetic
#include "lemC.h"
int main(int c,char**v){ Up up; if(c!=3){fprintf(stderr,"usage: cutcond n1 n2\n");return 2;} int a=arg(v[1]),b=arg(v[2]); long want=cases(a,b,1),done=0; D w=9; int bad=0,wn=0; for(int n=a;n<=b;n++){ done++; Loc L=localise(n,.01);
 D sm=(isqrt(I(2.0)*I((D)(n-2))/I((D)n)*(I(L.th)-I(1.0))/I((D)n))).hi(); D z=(I(L.xl)/(I(1.0)-I(L.xl))).lo(); D s=(I(2.0)/I((D)n)+I(sm)).hi();
 if(!(z>=s)){bad++;printf("BAD %d\n",n);} if(z/s<w){w=z/s;wn=n;} } printf("n=%d..%d bad=%d min (x/q)/(sigma/q)=%.4f at n=%d\n",a,b,bad,w,wn); return finish("cutcond",done,want,bad); }
