// Interval arithmetic with outward rounding. The rounding mode is FE_UPWARD throughout; an interval [l,h] is stored as (nl=-l, h).
// Compile with -O2 -frounding-math -ffp-contract=off (never -ffast-math). The interval operations use only + - * / sqrt, all correctly rounded by IEEE 754.
// The library's exp and log appear only in certS and certM, for the edges and centres of cells, and are widened by hand there.
#pragma once
#include <cfenv>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
typedef double D;
struct I{ D nl,h; I():nl(0),h(0){} I(D a):nl(-a),h(a){} I(D a,D b):nl(-a),h(b){} D lo()const{return -nl;} D hi()const{return h;} };
inline I operator+(I a,I b){I r;r.nl=a.nl+b.nl;r.h=a.h+b.h;return r;}
inline I operator-(I a){I r;r.nl=a.h;r.h=a.nl;return r;}
inline I operator-(I a,I b){return a+(-b);}
inline I operator*(I a,I b){
  I r;
  if(a.nl<=0&&b.nl<=0){ r.nl=(a.nl)*(-b.nl); r.h=a.h*b.h; return r; }           // both >= 0
  D al=-a.nl,bl=-b.nl;
  r.h=std::max(std::max(al*bl,al*b.h),std::max(a.h*bl,a.h*b.h));
  r.nl=std::max(std::max(a.nl*bl,a.nl*b.h),std::max((-a.h)*bl,(-a.h)*b.h));
  return r;}
inline I operator/(I a,I b){ if(!(b.lo()>0)){fprintf(stderr,"div\n");exit(3);} 
  I inv; inv.h=1.0/b.lo(); inv.nl=(-1.0)/b.h; return a*inv;}
inline I sq(I a){ D l=a.lo(),h=a.h; if(l>=0) return a*a; if(h<=0) return (-a)*(-a); D m=std::max(-l,h); return I(0,m*m);}
inline I isqrt(I a){ D l=std::max(a.lo(),0.0); D s=std::sqrt(l); s=std::nextafter(s,-1.0); return I(std::max(s,0.0),std::sqrt(a.h)); }
inline I ipow(I a,int k){ I r(1.0); while(k){ if(k&1) r=r*a; k>>=1; if(k) a=sq(a);} return r;}
inline I pos(I a){ return I(std::max(a.lo(),0.0),std::max(a.h,0.0)); }      // use only where the true value is known to be >= 0
inline I hull(I a,I b){ I r; r.nl=std::max(a.nl,b.nl); r.h=std::max(a.h,b.h); return r;}
// exp(-z) for z>=0: P(r)=sum_{i<=12} r^i/i!, r=z/2^s<=1/4; P(r)<=e^r<=P(r)+r^13/13!*2
inline I expm(I z){
  auto f=[](D zz,bool up)->D{ if(zz>700) return up?1e-300:0.0; int s=0; D t=zz; while(t>0.25){t*=0.5;s++;} // exact scaling
    I r(t),P(1.0); for(int i=12;i>=1;i--) P=I(1.0)+P*r/I((D)i);
    if(!up){ I e=ipow(r,13)*I(2.0)/I(6227020800.0); P=P+e; }
    for(int i=0;i<s;i++) P=P*P; I q=I(1.0)/P; return up?q.h:q.lo(); };
  return I(f(std::max(z.hi(),0.0),false),f(std::max(z.lo(),0.0),true)); }
// Every main prints how many cases were done and how many were expected, and returns 1 unless all of them passed.
inline int finish(const char*what,long done,long expected,long failed){ bool ok=failed==0&&done==expected&&expected>0;
  printf("%s: %ld of %ld done, %ld failed\n%s\n",what,done,expected,failed,ok?"ALL OK":"SOME FAILED"); return ok?0:1; }
inline int arg(const char*s){ char*e; long v=strtol(s,&e,10); if(*s==0||*e||v<-1000000||v>1000000){ fprintf(stderr,"not a whole number: %s\n",s); exit(2);} return (int)v; }
inline D num(const char*s){ char*e; D v=strtod(s,&e); if(*s==0||*e||!std::isfinite(v)){ fprintf(stderr,"not a number: %s\n",s); exit(2);} return v; }
inline long cases(int a,int b,int st){ if(a<2||b<a||st<1){ fprintf(stderr,"bad range %d %d %d\n",a,b,st); exit(2);} return (b-a)/st+1; }
struct Up{ Up(){ if(fesetround(FE_UPWARD)) exit(4);} };
