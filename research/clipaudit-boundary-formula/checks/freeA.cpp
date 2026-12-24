// Fair walk; with -DFLOOR=14 the low states are given up below -14 sqrt t instead of -7 sqrt t (program freeG).
// Upper bound (mode U) for the fair walk: P(max_{1<=t<=n} S_t/sqrt t >= b), b=p/1e6; directed rounding; several horizons in one pass.
#define NOMAIN
#ifndef FLOOR
#define FLOOR 7
#endif
#include "dpA.cpp"
int main(int c,char**v){ // args: threads, horizons in increasing order ; stdin: p values
  int nt=atoi(v[1]); vector<ll> H; for(int i=2;i<c;i++)H.push_back(atoll(v[i])); ll n=H.back(); vector<ll> P; ll p; while(scanf("%lld",&p)==1)P.push_back(p); vector<vector<double>> R(P.size(),vector<double>(H.size(),0.));
  atomic<size_t> k(0); vector<thread> T; for(int i=0;i<nt;i++)T.emplace_back([&]{ for(size_t q;(q=k++)<P.size();){ fesetround(FE_UPWARD); ll p=P[q];
    ll W=(ll)(26*sqrt((double)n))+4000; // width of the buffer
    // stored by a=(s+t)/2 = ups so far; the window is moved by re-basing
    vector<double> a(2*W+8,0.),b(2*W+8,0.); ll base=0; // a-index stored at a-base+W
    ll lo=0,hi=0; a[W]=1; double hit=0,lost=0; ll st=0,fl=0; size_t hh=0;
    for(ll t=1;t<=n;t++){ double*V=a.data()+W-base,*X=b.data()+W-base; V[hi+1]=0; V[lo-1]=0;
      for(ll i=lo;i<=hi+1;i++) X[i]=(V[i]+V[i-1])*0.5;
      hi++; while((LL)st*st*Q*Q<(LL)p*p*t) st++;
      while(hi>=lo&&2*hi-t>=st){hit+=X[hi];X[hi]=0;hi--;}
      if((t&63)==0) fl=(ll)(FLOOR*sqrt((double)t))+1;
      while(lo<=hi&&2*lo-t<-fl-64){lost+=X[lo];X[lo]=0;lo++;}
      while(hh<H.size()&&H[hh]==t){R[q][hh]=hit+lost;hh++;}
      a.swap(b);
      if(hi-base>W-4){ ll nb=lo+(hi-lo)/2; vector<double> z(2*W+8,0.); for(ll i=lo;i<=hi;i++) z[i-nb+W]=a[i-base+W]; a.swap(z); fill(b.begin(),b.end(),0.); base=nb; }
    } fesetround(FE_TONEAREST);} }); for(auto&t:T)t.join();
  for(size_t i=0;i<P.size();i++)for(size_t h=0;h<H.size();h++)printf("%lld %lld %a %.10g\n",H[h],P[i],R[i][h],R[i][h]); }
