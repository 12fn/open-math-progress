// Program A. Works from the definition: tied walk without replacement, transition probabilities (ballots left)/(all left).
// Directed rounding: mode U gives a number >= P(max_{1<=t<=n} S_t/sqrt t >= b), mode L a number <= it. b=p/Q exactly
// (Q=10^6, or 10^9 for the program dpA9, compiled with -DSCALE=1000000000).
// Compile WITHOUT -ffast-math:  g++ -O3 -frounding-math -ffp-contract=off -pthread
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cmath>
#include <cfenv>
#include <vector>
#include <thread>
#include <atomic>
#include <string>
#ifdef __FAST_MATH__
#error "no fast math"
#endif
#pragma STDC FENV_ACCESS ON
using namespace std; typedef long long ll; typedef __int128 LL;
#ifndef SCALE
#define SCALE 1000000
#endif
const ll Q=SCALE;
// end: S_n (0 for even n, +1 or -1 for odd n). floorc: states below -floorc*sqrt(t) are given up (added to the risk in mode U).
double risk(ll n,int end,ll p,bool up,double floorc=7.0){
  fesetround(up?FE_UPWARD:FE_DOWNWARD);
  ll A=(n+end)/2,D=(n-end)/2;            // ups and downs in the population
  // v indexed by a = ups so far, window [lo,hi]
  vector<double> v(A+3,0.),w(A+3,0.); v[1]=1.; // shift index by 1 so that a-1 is always legal
  ll lo=0,hi=0; double hit=0,lost=0; ll st=0; // st = least s>=0 with s*s*Q*Q>=p*p*t
  ll fl=0;
  for(ll t=1;t<=n;t++){
    double rem=(double)(n-t+1);
    ll nh=min(hi+1,A);
    double*W=w.data()+1;const double*V=v.data()+1;
    // new[a]=old[a]*(D-(t-1-a))/rem + old[a-1]*(A-(a-1))/rem
    double c0=(double)(D-t+1), A1=(double)(A+1);
    v[hi+2]=0; if(lo>=0) v[lo]=0;
    for(int a=(int)lo;a<=(int)nh;a++){ double x=(double)a; double dn=c0+x; if(dn<0)dn=0; W[a]=(V[a]*dn+V[a-1]*(A1-x))/rem; }
    lo=max(lo,t-D); hi=nh;
    while((LL)st*st*Q*Q<(LL)p*p*t) st++;
    while(hi>=lo && 2*hi-t>=st && 2*hi-t>=0){ hit+=W[hi]; W[hi]=0; hi--; }
    if((t&63)==0) fl=(ll)(floorc*sqrt((double)t))+1;   // floor only moved now and then; any choice is legitimate
    while(lo<=hi && 2*lo-t<-fl-64){ lost+=W[lo]; W[lo]=0; lo++; }
    if(lo>hi) break;
    v.swap(w);
  }
  double r=up?hit+lost:hit; fesetround(FE_TONEAREST); return r;
}
#ifndef NOMAIN
// usage: dpA < lines "n end p mode(U/L)" ; prints same with hex and decimal value
int main(int c,char**v){ int nt=c>1?atoi(v[1]):4; double fc=c>2?atof(v[2]):7.0; struct J{ll n;int e;ll p;char m;double r;}; vector<J> j; J x; 
  while(scanf("%lld %d %lld %c",&x.n,&x.e,&x.p,&x.m)==4) j.push_back(x);
  atomic<size_t> k(0); vector<thread> T; for(int i=0;i<nt;i++) T.emplace_back([&]{ for(size_t q;(q=k++)<j.size();) j[q].r=risk(j[q].n,j[q].e,j[q].p,j[q].m=='U',fc); }); for(auto&t:T)t.join();
  for(auto&q:j) printf("%lld %d %lld %c %a %.10g\n",q.n,q.e,q.p,q.m,q.r,q.r); }
#endif
