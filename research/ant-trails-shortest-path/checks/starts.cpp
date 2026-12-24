// The six-vertex network of the README, written for this page; shares no code with the other programs. Double precision, full model, additive growth.
// Edges 0 s-u, 1 u-d, 2 u-x, 3 x-u, 4 s-a, 5 a-b, 6 b-d. Scents are scaled (source's scent = scaled * delta/(1-delta)).
// All scents and flows carry the common factor 2^880, which changes no share and keeps very small scents away from underflow.
// usage: starts example               the README example, to 1e6 steps, and the same without the edge pair u-x, x-u, to 1e8 steps
//        starts far                   one start with scents between 1/30 and 30, 3e8 steps (numbers only, no proof)
//        starts random KIND delta runs T seed
//               KIND ones, uniform: no ants inside, the source's scent 1 or uniform in (0,1)
//                    decade: scaled scent log-uniform in [0.1,10];  wide: mirror-symmetric, log-uniform in [e^-6,e^9], inflow growth log-uniform in [e^-9,e^2]
//               For ones, uniform and decade a run whose share is still falling is continued, up to 32768 T, until it rises.
// A share that is still falling at the end is counted as "undecided", never as a trap.
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <algorithm>
static const double S=std::ldexp(1.0,880);
struct State { double p[7]; double fu=0, fx=0, fa=0, fb=0, bu=0, bx=0, ba=0, bb=0; bool pair=true; };
static void fail(const char* w) { printf("FAILED: %s\n",w); exit(1); }
static inline void shares(const State& z, double& a, double& c) { a=z.p[0]/(z.p[0]+z.p[4]); c=z.p[1]/(z.p[1]+z.p[6]); }
static inline void step(State& z, double f, double b, double delta) {
  double* p=z.p; const double e=1-delta; f*=S; b*=S;
  const double os=f/(p[0]+p[4]), ou=z.fu/(p[1]+p[2]), id=b/(p[1]+p[6]), iu=z.bu/(p[0]+p[3]);
  const double f0=os*p[0], f4=os*p[4], f1=ou*p[1], f2=ou*p[2], b1=id*p[1], b6=id*p[6], b0=iu*p[0], b3=iu*p[3];
  p[0]=delta*p[0]+e*(f0+b0); p[1]=delta*p[1]+e*(f1+b1);
  if (z.pair) { p[2]=delta*p[2]+e*(f2+z.bx); p[3]=delta*p[3]+e*(z.fx+b3); }
  p[4]=delta*p[4]+e*(f4+z.ba); p[5]=delta*p[5]+e*(z.fa+z.bb); p[6]=delta*p[6]+e*(z.fb+b6);
  const double nfu=f0+z.fx, nbu=b1+z.bx;
  z.fx=f2; z.bx=b3; z.fb=z.fa; z.fa=f4; z.ba=z.bb; z.bb=b6; z.fu=nfu; z.bu=nbu;
}
static void put(State& z, const double* p) { for (int i=0;i<7;i++) z.p[i]=p[i]*S; }
static int example() {
  const double q=1e30, want[]={0,1e1,1e2,1e3,4060,1e4,1e5,1e6,1e7,1e8};
  double got[2][10];
  for (int w=0; w<2; w++) {
    State z; z.pair=w==0; const double p[7]={1,1,w?0:q,w?0:q,2,2,2}; put(z,p); int j=0;
    printf("delta 0.5 alpha 0.01 f0 1 b0 1, no ants inside, scaled scent 1 on s-u, u-d, 2 on s-a, a-b, b-d, %s\n",w?"edges u-x, x-u removed":"1e30 on u-x, x-u");
    for (long t=0;;t++) {
      if (t==(long)want[j]) { double a,c; shares(z,a,c); if (std::fabs(a-c)>1e-9*a) fail("the two shares differ on a mirror-symmetric start"); got[w][j]=a; printf("  t %9ld  share of the shortest path at s and at d %.4e\n",t,a); if (++j==(w?10:8)) break; }
      step(z,1+.01*t,1+.01*t,.5);
    }
  }
  // frozen numbers, printed in README.md
  static const double A[]={0.333333,0.0450763,4.4010e-13,2.0659e-13,7.8684e-14,1.8460e-14,8.6186e-23,7.3317e-104}, B[]={0.333333,0.38522,0.41211,0.48973,0.54986,0.58890,0.68274,0.76287,0.82717,0.87644};
  for (int j=0;j<10;j++) if ((j<8 && !(std::fabs(got[0][j]/A[j]-1)<2e-3)) || !(std::fabs(got[1][j]/B[j]-1)<2e-4)) fail("a number of the example has changed");
  return 0;
}
static int far() {
  State z; const double p[7]={1/30.,1,1,30,30,1,1}; put(z,p); const double al=.01, delta=.1;
  printf("delta 0.1 alpha 0.01 f0 1 b0 0.5, no ants inside, scaled scent s-u 1/30, u-d 1, u-x 1, x-u 30, s-a 30, a-b 1, b-d 1\n");
  // the shares swing with growing amplitude, so one instant says little: print the largest share over each window
  const long T=300000000; long a0=0, a1=1000; double m0=0,m1=0,low=1e300,last=2; bool fall=true;
  for (long t=0;t<=T;t++) {
    double a,c; shares(z,a,c); m0=std::max(m0,a); m1=std::max(m1,c); low=std::min(low,std::min(z.p[0],z.p[1]));
    if (t==a1) { printf("  t from %9ld to %9ld: largest share of s-u %.3e, of u-d %.3e\n",a0,a1,m0,m1); double m=std::max(m0,m1); fall=fall&&m<last; last=m; m0=m1=0; a0=a1; a1 = a1==100000000 ? T : a1*10; }
    step(z,1+al*t,.5+al*t,delta);
  }
  printf("  smallest scent on the shortest path, scaled: 10^%.0f\n",std::log10(low)-std::log10(S)); if (!(low>1e-300)) fail("underflow");
  if (!fall || !(last>1.5e-12 && last<3.5e-12)) fail("the numbers have changed");
  return 0;
}
static int randoms(const char* k, double delta, int runs, long T, long seed) {
  const int kind = !strcmp(k,"ones")?0:!strcmp(k,"uniform")?1:!strcmp(k,"decade")?2:!strcmp(k,"wide")?3:-1; if (kind<0) return 2;
  std::mt19937_64 g(seed); auto U=[&](double a,double b){ return a+(b-a)*(g()>>11)*(1/9007199254740992.0); };
  int rising=0, there=0, open=0, tiny=0; double lowest=1, lowend=1; long longest=0;
  for (int r=0;r<runs;r++) {
    State z; double p[7]; for (double& q:p) q = kind==0?1:kind==1?U(1e-9,1):kind==2?std::pow(10,U(-1,1)):std::exp(U(-6,9));
    if (kind<2) for (double& q:p) q*=(1-delta)/delta;
    if (kind==3) { p[1]=p[0]; p[3]=p[2]; p[6]=p[4]; }
    put(z,p); const double al=kind==3?std::exp(U(-9,2)):std::exp(U(-7,1)), f0=1, b0=kind==2?std::exp(U(-1,1)):1; double h=0, m=0, w1=0, w2=0;
    // the largest share over the last half of the run against the quarter before it; kinds other than "wide" go on, doubling the time, while that is still falling
    long t=0, end=T;
    for (;;) {
      for (;t<=end;t++) { double a,c; shares(z,a,c); m=std::min(a,c); lowest=std::min(lowest,m); if (t>end/4&&t<=end/2&&end==T) w1=std::max(w1,m); if (t>end/2) w2=std::max(w2,m); step(z,f0+al*t,b0+al*t,delta); }
      if (kind==3 || !(m<=.9) || !(w2<=w1) || end>=T*32768) break;
      w1=w2; w2=0; end*=2;
    }
    longest=std::max(longest,end);
    if (!(m>0) || !(w1>0)) fail("not a number or zero"); h=w2;
    if (m>.9) there++; else if (h>w1) rising++; else open++;
    if (h<1e-6) tiny++; lowend=std::min(lowend,m);
  }
  printf("%-7s delta %.1f runs %d steps %ld: above 0.9: %d, rising: %d, falling at the end (undecided): %d, below 1e-6 all through the second half: %d, lowest share seen %.1e, lowest at the end %.1e, longest run %ld steps\n",k,delta,runs,T,there,rising,open,tiny,lowest,lowend,longest);
  if (kind<3 && lowend<1e-6) fail("a start of the paper's kind, or one within a factor 10, went below 1e-6");
  if (kind<3 && open) fail("a run of these kinds is still falling at the end, so nothing can be said about it");
  if (kind==3 && !tiny) fail("no trap among the wide starts, but the README reports some");
  return 0;
}
int main(int n, char** v) {
  int c=2;
  if (n==2 && !strcmp(v[1],"example")) c=example();
  if (n==2 && !strcmp(v[1],"far")) c=far();
  if (n==7 && !strcmp(v[1],"random")) c=randoms(v[2],atof(v[3]),atoi(v[4]),atol(v[5]),atol(v[6]));
  if (c==0) puts("ALL OK"); if (c==2) fprintf(stderr,"usage: starts example | starts far | starts random ones|uniform|decade|wide delta runs T seed\n");
  return c;
}
