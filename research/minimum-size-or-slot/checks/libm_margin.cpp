// How far are the C library's exp and log (double) from their long double versions? cert.cpp needs a relative error below 1e-12.
// Random points in the ranges cert.cpp uses. This is a test at random points, not a proof. usage: libm_margin [N]
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
int main(int c,char**v){long N=c>1?atol(v[1]):1000000;std::mt19937_64 g(11);std::uniform_real_distribution<double>U(0,1);double we=0,wl=0;
  if(sizeof(long double)<=sizeof(double)||N<1){puts("long double is no wider than double here: nothing can be tested");return 1;}
  for(long i=0;i<N;i++){double x=-700*pow(U(g),3);long double t=expl((long double)x);double e=fabsl((exp(x)-t)/t);if(!(e<=we))we=e;
    double y=i%2?U(g)+1e-300:1-1e-9-U(g)*1e-1;t=logl((long double)y);e=fabsl((log(y)-t)/t);if(!(e<=wl))wl=e;}
  printf("%ld random points: largest relative error exp %.2g, log %.2g (allowed 1e-12)\n",N,we,wl);return !(we<1e-13&&wl<1e-13);}
