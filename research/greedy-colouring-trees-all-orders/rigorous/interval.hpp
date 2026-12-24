// Interval arithmetic with outward rounding, own log/exp/pow with proved remainders.
// Only assumption: IEEE-754 double arithmetic, round to nearest (+,-,*,/ correctly rounded).
#pragma once
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
struct Iv{ double lo,hi; Iv():lo(0),hi(0){} Iv(double x):lo(x),hi(x){} Iv(double a,double b):lo(a),hi(b){} };
// x*(1+-2^-52) +- 2^-1074-ish : at least one ulp outwards
static inline double up(double x){ return x + (std::fabs(x)*0x1p-52 + 0x1p-1060); }
static inline double dn(double x){ return x - (std::fabs(x)*0x1p-52 + 0x1p-1060); }
static inline Iv operator+(Iv a,Iv b){ return {dn(a.lo+b.lo),up(a.hi+b.hi)}; }
static inline Iv operator-(Iv a,Iv b){ return {dn(a.lo-b.hi),up(a.hi-b.lo)}; }
static inline Iv operator-(Iv a){ return {-a.hi,-a.lo}; }
static inline Iv operator*(Iv a,Iv b){
  double p=a.lo*b.lo,q=a.lo*b.hi,r=a.hi*b.lo,s=a.hi*b.hi;
  return {dn(std::min(std::min(p,q),std::min(r,s))),up(std::max(std::max(p,q),std::max(r,s)))}; }
static inline Iv operator/(Iv a,Iv b){
  if(b.lo<=0&&b.hi>=0){ fprintf(stderr,"division by an interval with 0\n"); abort(); }
  double p=a.lo/b.lo,q=a.lo/b.hi,r=a.hi/b.lo,s=a.hi/b.hi;
  return {dn(std::min(std::min(p,q),std::min(r,s))),up(std::max(std::max(p,q),std::max(r,s)))}; }
static inline Iv hull(Iv a,Iv b){ return {std::min(a.lo,b.lo),std::max(a.hi,b.hi)}; }
static inline Iv imax(Iv a,Iv b){ return {std::max(a.lo,b.lo),std::max(a.hi,b.hi)}; }
static inline Iv imin(Iv a,Iv b){ return {std::min(a.lo,b.lo),std::min(a.hi,b.hi)}; }
static inline Iv pos(Iv a){ return imax(a,Iv(0.0)); }
static inline Iv sqr(Iv a){ Iv r=a*a; if(r.lo<0) r.lo=0; return r; }
// 2*artanh(s) for |s|<=0.18: partial sum to s^27 and remainder 2|s|^29/(29(1-s^2)) <= 0.08|s|^29
static inline Iv atanh2(Iv s){
  Iv q=sqr(s), r=Iv(2.0)/Iv(27.0);
  for(int k=25;k>=1;k-=2) r=r*q+Iv(2.0)/Iv((double)k);
  r=r*s; double m=std::max(std::fabs(s.lo),std::fabs(s.hi)); if(m>0.18) abort();
  double m2=m*m,m4=m2*m2,m8=m4*m4,m16=m8*m8; double rem=0.09*m16*m8*m4*m+0x1p-1000;
  return {dn(r.lo-rem),up(r.hi+rem)}; }
static inline Iv ln2(){ static const Iv L=Iv(3.0)*atanh2(Iv(1.0)/Iv(9.0))+atanh2(Iv(3.0)/Iv(253.0)); return L; } // 3 log(5/4)+log(128/125)
static inline Iv ilog1(double x){ // x>0, a point
  if(!(x>0)){ fprintf(stderr,"log of nonpositive\n"); abort(); }
  int e; double m=std::frexp(x,&e); if(m<0.70710678){ m*=2; e--; }   // m in [0.7071,1.4143), exact
  Iv s=(Iv(m)-Iv(1.0))/(Iv(m)+Iv(1.0)); 
  return atanh2(s)+Iv((double)e)*ln2(); }
static inline Iv ilog(Iv a){ if(a.lo==a.hi) return ilog1(a.lo); return {ilog1(a.lo).lo,ilog1(a.hi).hi}; }
static inline Iv iexp1(double x){
  if(x<-700) return {0.0,1e-300}; if(x>700) abort();
  double n=std::nearbyint(x/0.6931471805599453); Iv r=Iv(x)-Iv(n)*ln2(); // |r|<0.35
  Iv s(1.0); for(int k=17;k>=1;k--) s=s*r/Iv((double)k)+Iv(1.0);
  double rem=2e-24; s=Iv(dn(s.lo-rem),up(s.hi+rem));   // sum_{k>=18} 0.35^k/k! < 1e-24
  double p=std::ldexp(1.0,(int)n); return s*Iv(p); }
static inline Iv iexp(Iv a){ if(a.lo==a.hi) return iexp1(a.lo); return {iexp1(a.lo).lo,iexp1(a.hi).hi}; }
static inline Iv ipow(Iv x,Iv y){ return iexp(y*ilog(x)); } // x>0
static inline Iv ipown(Iv x,int n){ Iv r(1.0); for(int i=0;i<n;i++) r=r*x; return r; }
static inline Iv ln1p(Iv y){ // y>=0 ; accurate for small y: log(1+y)=2artanh(y/(2+y))
  if(y.hi<0.4) { return atanh2(y/(Iv(2.0)+y)); } return ilog(Iv(1.0)+y); }
