#include "lemC.h"
struct Bx{D a,b,c,d;};
// Section 5a, one n at a time.   usage: certC n1 n2 step
int main(int c,char**v){ Up up; if(c!=4){fprintf(stderr,"usage: certC n1 n2 step\n");return 2;} int a=arg(v[1]),b=arg(v[2]),st=arg(v[3]); long want=cases(a,b,st),done=0,failed=0; if(b>3086){fprintf(stderr,"Lemma 4 is certified for eps>=.018 only, so n<=3086\n");return 2;} D rel=.01;
 for(int n=a;n<=b;n+=st){ Loc L=localise(n,rel); D sm=n==2?0:(isqrt(I(2.0)*I((D)(n-2))/I((D)n)*(I(L.th)-I(1.0))/I((D)n))).hi();
  std::vector<Bx> Q{{L.xl,L.xt,-sm,sm}}; long nb=0; D worst=0; bool ok=true; int M=n<16?100000:n<30?50:n<60?36:n<300?26:20;
  while(!Q.empty()){ Bx z=Q.back();Q.pop_back(); nb++; if(nb>200000){ok=false;break;} D tl=L.theta(z.a,z.b); if(tl==0) continue; D r=ratioC(n,I(z.a,z.b),I(z.c,z.d),tl,M); if(r<1){worst=std::max(worst,r);continue;}
    if((z.b-z.a)/L.x0*std::sqrt(4.0) > (z.d-z.c)*n*0.5||n==2){D m=(z.a+z.b)/2;Q.push_back({z.a,m,z.c,z.d});Q.push_back({m,z.b,z.c,z.d});}
    else {D m=(z.c+z.d)/2;Q.push_back({z.a,z.b,z.c,m});Q.push_back({z.a,z.b,m,z.d});} if((z.b-z.a)<1e-7){ok=false;printf("stuck %g %g %g %g r=%g\n",z.a,z.b,z.c,z.d,r);break;} }
  if((n>=61&&!(L.th<=1.0477))||(n>=3000&&!(L.th<=1.0156))){ok=false;puts("theta is larger than the text uses");} printf("%s n=%d theta=%.5f boxes=%ld worst=%.3f\n",ok?"OK":"FAIL",n,L.th,nb,worst); fflush(stdout); done++; failed+=!ok; }
 return finish("certC",done,want,failed); }
