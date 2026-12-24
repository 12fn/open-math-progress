// second program: 8-lane interval arithmetic with the processor's directed rounding (AVX-512 embedded rounding).
// No libm function is trusted: exp, sin, cos and the entire functions below are Taylor sums with explicit remainders.
#pragma once
#include <immintrin.h>
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
typedef __m512d D8;
#define RDN (_MM_FROUND_TO_NEG_INF|_MM_FROUND_NO_EXC)
#define RUP (_MM_FROUND_TO_POS_INF|_MM_FROUND_NO_EXC)
#define FI inline __attribute__((always_inline))
FI D8 S1d(double x){return _mm512_set1_pd(x);}
FI D8 neg(D8 x){return _mm512_xor_pd(x,_mm512_set1_pd(-0.0));}
FI D8 mn(D8 a,D8 b){return _mm512_min_pd(a,b);} FI D8 mx(D8 a,D8 b){return _mm512_max_pd(a,b);}
struct V{D8 l,u; V(){} V(D8 a,D8 b):l(a),u(b){} explicit V(double x):l(S1d(x)),u(S1d(x)){} V(double a,double b):l(S1d(a)),u(S1d(b)){} };
FI V operator+(V x,V y){return V(_mm512_add_round_pd(x.l,y.l,RDN),_mm512_add_round_pd(x.u,y.u,RUP));}
FI V operator-(V x,V y){return V(_mm512_sub_round_pd(x.l,y.u,RDN),_mm512_sub_round_pd(x.u,y.l,RUP));}
FI V operator-(V x){return V(neg(x.u),neg(x.l));}
FI V operator*(V x,V y){
  D8 a=mn(mn(_mm512_mul_round_pd(x.l,y.l,RDN),_mm512_mul_round_pd(x.l,y.u,RDN)),mn(_mm512_mul_round_pd(x.u,y.l,RDN),_mm512_mul_round_pd(x.u,y.u,RDN)));
  D8 b=mx(mx(_mm512_mul_round_pd(x.l,y.l,RUP),_mm512_mul_round_pd(x.l,y.u,RUP)),mx(_mm512_mul_round_pd(x.u,y.l,RUP),_mm512_mul_round_pd(x.u,y.u,RUP)));
  return V(a,b);}
// multiplication by a nonnegative exact constant
FI V mulp(V x,double c){D8 k=S1d(c);return V(_mm512_mul_round_pd(x.l,k,RDN),_mm512_mul_round_pd(x.u,k,RUP));}
FI bool any0(V y){__mmask8 m=_mm512_cmp_pd_mask(y.l,_mm512_setzero_pd(),_CMP_LE_OQ)&_mm512_cmp_pd_mask(y.u,_mm512_setzero_pd(),_CMP_GE_OQ);return m!=0;}
FI V inv(V y){ if(any0(y)){fprintf(stderr,"division by an interval with 0\n");abort();} D8 o=S1d(1);return V(_mm512_div_round_pd(o,y.u,RDN),_mm512_div_round_pd(o,y.l,RUP));}
FI V operator/(V x,V y){return x*inv(y);}
FI V sq(V x){ D8 z=_mm512_setzero_pd(); D8 lo=mx(mx(x.l,neg(x.u)),z), hi=mx(neg(x.l),x.u); return V(_mm512_mul_round_pd(lo,lo,RDN),_mm512_mul_round_pd(hi,hi,RUP));}
FI V hull(V x,V y){return V(mn(x.l,y.l),mx(x.u,y.u));}
FI V meet(V x,V y){return V(mx(x.l,y.l),mn(x.u,y.u));}
FI V blend(__mmask8 m,V a,V b){return V(_mm512_mask_blend_pd(m,a.l,b.l),_mm512_mask_blend_pd(m,a.u,b.u));} // m?b:a
FI D8 midp(V x){return _mm512_mul_pd(S1d(.5),_mm512_add_pd(x.l,x.u));}
FI D8 radp(V x,D8 m){return mx(_mm512_sub_round_pd(x.u,m,RUP),_mm512_sub_round_pd(m,x.l,RUP));}
FI V pm(D8 r){return V(neg(r),r);} // [-r,r]
FI V mag(V x){D8 m=mx(neg(x.l),x.u);return V(m,m);}
FI V horner(const V*c,int n,V x){V r=c[n];for(int k=n-1;k>=0;k--)r=r*x+c[k];return r;}
FI double lo8(V x){alignas(64) double a[8];_mm512_store_pd(a,x.l);double r=a[0];for(int i=1;i<8;i++)r=std::min(r,a[i]);return r;}
FI double hi8(V x){alignas(64) double a[8];_mm512_store_pd(a,x.u);double r=a[0];for(int i=1;i<8;i++)r=std::max(r,a[i]);return r;}
FI double lane(D8 x,int i){alignas(64) double a[8];_mm512_store_pd(a,x);return a[i];}
FI V hsum(V x){ // sum over the lanes, every lane of the result encloses it
  V y=V(_mm512_shuffle_f64x2(x.l,x.l,0x4E),_mm512_shuffle_f64x2(x.u,x.u,0x4E)); x=x+y;
  y=V(_mm512_shuffle_f64x2(x.l,x.l,0xB1),_mm512_shuffle_f64x2(x.u,x.u,0xB1)); x=x+y;
  y=V(_mm512_permute_pd(x.l,0x55),_mm512_permute_pd(x.u,0x55)); return x+y;}
static V PI_,TWOPI,HPI,LN2,INVFACT[40],
  cS[10],cC[10],cE[15],cE0[24],cE1[30],cC2[18],cC2a[18],cC2b[18],cS1[18],cS1a[18],cS1b[18],cC4[18],cC4a[18];
static void vinit(){
  PI_=V(3.141592653589793,3.1415926535897936); // the two doubles around pi
  TWOPI=mulp(PI_,2);HPI=mulp(PI_,.5); LN2=V(0.6931471805599453,0.6931471805599454); // double below / above ln 2
  INVFACT[0]=V(1.);for(int i=1;i<40;i++)INVFACT[i]=INVFACT[i-1]/V((double)i);
  auto sg=[](int k,V x){return k&1?-x:x;};
  for(int k=0;k<10;k++){cS[k]=sg(k,INVFACT[2*k+1]);cC[k]=sg(k,INVFACT[2*k]);}
  for(int k=0;k<15;k++)cE[k]=INVFACT[k];
  for(int k=0;k<24;k++)cE0[k]=sg(k,INVFACT[k+1]);
  for(int k=0;k<30;k++)cE1[k]=sg(k+1,mulp(INVFACT[k+2],k+1.));
  for(int k=0;k<17;k++){ // (1-cos z)/z^2 = sum (-1)^k q^k/(2k+2)!, sin z/z = sum (-1)^k q^k/(2k+1)!, q=z^2
    cC2[k]=sg(k,INVFACT[2*k+2]); cS1[k]=sg(k,INVFACT[2*k+1]); cC4[k]=sg(k,INVFACT[2*k+4]);
    if(k<16){ double n=2*(k+1); cC2a[k]=sg(k+1,mulp(INVFACT[2*k+4],n)); cS1a[k]=sg(k+1,mulp(INVFACT[2*k+3],n)); if(2*k+6<40)cC4a[k]=sg(k+1,mulp(INVFACT[2*k+6],n)); // derivative = z * sum
      cC2b[k]=sg(k+1,mulp(INVFACT[2*k+4],n*(n-1))); cS1b[k]=sg(k+1,mulp(INVFACT[2*k+3],n*(n-1))); } }
}
FI V E1em(double e){return V(-e,e);}
// sin and cos at points
FI void sincosP(D8 m,V&s,V&c){ D8 k=_mm512_roundscale_pd(_mm512_mul_pd(m,S1d(0.63661977236758134)),_MM_FROUND_TO_NEAREST_INT|_MM_FROUND_NO_EXC);
  V r=V(m,m)-V(k,k)*HPI; if(hi8(mag(r))>.8||hi8(mag(V(k,k)))>1e6){fprintf(stderr,"sincos range\n");abort();}
  V q=sq(r); V S=r*horner(cS,9,q)+E1em(1e-19*4), C=horner(cC,9,q)+E1em(1e-19); // remainders: .8^21/21! <2e-22, .8^20/20! <5e-21
  __m256i ki=_mm512_cvtpd_epi32(k); __m256i one=_mm256_set1_epi32(1),two=_mm256_set1_epi32(2);
  __mmask8 od=_mm256_test_epi32_mask(ki,one), hb=_mm256_test_epi32_mask(ki,two); __mmask8 cn=od^hb;
  V s0=blend(od,S,C),c0=blend(od,C,S); s=blend(hb,s0,-s0); c=blend(cn,c0,-c0); }
FI void sincosV(V x,V&s,V&c){ D8 m=midp(x),w=radp(x,m); V S,C; sincosP(m,S,C); V W(w,w); D8 h=(W*W).u; h=_mm512_mul_round_pd(h,S1d(.5),RUP); V as=mag(S),ac=mag(C); V one(-1.,1.);
  D8 es=_mm512_add_round_pd((ac*W).u,h,RUP),ec=_mm512_add_round_pd((as*W).u,h,RUP); s=meet(S+pm(es),one); c=meet(C+pm(ec),one);}
// exp at points
FI V expP(D8 x){ __mmask8 sm=_mm512_cmp_pd_mask(x,S1d(-690),_CMP_LT_OQ); D8 y=mx(x,S1d(-690)); if(_mm512_cmp_pd_mask(y,S1d(600),_CMP_GT_OQ)){fprintf(stderr,"exp range\n");abort();}
  D8 k=_mm512_roundscale_pd(_mm512_mul_pd(y,S1d(1.4426950408889634)),_MM_FROUND_TO_NEAREST_INT|_MM_FROUND_NO_EXC); V r=V(y,y)-V(k,k)*LN2; if(hi8(mag(r))>.36){fprintf(stderr,"exp red\n");abort();}
  V e=horner(cE,14,r)+E1em(1e-18); // .36^15/15! e^.36 < 3e-19
  V z(_mm512_scalef_round_pd(e.l,k,RDN),_mm512_scalef_round_pd(e.u,k,RUP)); z.l=_mm512_mask_blend_pd(sm,z.l,_mm512_setzero_pd()); return z; }
FI V Exp(V x){return V(expP(x.l).l,expP(x.u).u);}
// E0(z)=(1-e^-z)/z decreasing, E1=E0' increasing, z>=0
FI V E0P(D8 z){ __mmask8 big=_mm512_cmp_pd_mask(z,S1d(1),_CMP_GE_OQ); V zs(mn(z,S1d(1)),mn(z,S1d(1))); V a=horner(cE0,20,zs)+E1em(1e-19); // 1/22! ~ 9e-22
  if(!big)return a; D8 zb=mx(z,S1d(1)); V b=(V(1.)-expP(neg(zb)))/V(zb,zb); return blend(big,a,b);}
FI V E1P(D8 z){ __mmask8 big=_mm512_cmp_pd_mask(z,S1d(2),_CMP_GE_OQ); V zs(mn(z,S1d(2)),mn(z,S1d(2))); V a=horner(cE1,28,zs)+E1em(1e-20); // 2^29*30/31! ~ 2e-24
  if(!big)return a; D8 zb=mx(z,S1d(2)); V Z(zb,zb); V b=((V(1.)+Z)*expP(neg(zb))-V(1.))/sq(Z); return blend(big,a,b);}
FI V clip0(V z){D8 o=_mm512_setzero_pd();return V(mx(z.l,o),mx(z.u,o));}
FI V E0V(V z){z=clip0(z);return V(E0P(z.u).l,E0P(z.l).u);} FI V E1V(V z){z=clip0(z);return V(E1P(z.l).l,E1P(z.u).u);}
// C2(z)=(1-cos z)/z^2, S1(z)=sin z/z with two derivatives at a point (z any sign); series for |z|<3 (terms to z^32/34!), closed form beyond
struct CS{V c0,c1,c2,s0,s1,s2;};
FI CS csP(D8 m){ CS r; V Z(m,m); D8 am=_mm512_abs_pd(m); __mmask8 big=_mm512_cmp_pd_mask(am,S1d(3),_CMP_GE_OQ);
  { D8 ms=mx(mn(m,S1d(3)),S1d(-3)); V z(ms,ms),q=sq(z); V e=E1em(1e-17); r.c0=horner(cC2,16,q)+e; r.c1=z*horner(cC2a,15,q)+e; r.c2=horner(cC2b,15,q)+e; r.s0=horner(cS1,16,q)+e; r.s1=z*horner(cS1a,15,q)+e; r.s2=horner(cS1b,15,q)+e; }
  // first omitted terms: at most 32*31*3^32/36! < 1e-18 for the C2 family, 34*33*3^32/35! ~ 2e-22*...
  if(big){ D8 mb=_mm512_mask_blend_pd(big,S1d(4),m); V z(mb,mb),s,c; sincosP(mb,s,c); V o=V(1.)-c,q=sq(z),i=inv(z),i2=sq(i); 
    CS t; t.c0=o*i2; t.c1=(z*s-mulp(o,2))*(i2*i); t.c2=(q*c-mulp(z*s,4)+mulp(o,6))*sq(i2); t.s0=s*i; t.s1=(z*c-s)*i2; t.s2=(mulp(s,2)-q*s-mulp(z*c,2))*(i2*i);
    r.c0=blend(big,r.c0,t.c0);r.c1=blend(big,r.c1,t.c1);r.c2=blend(big,r.c2,t.c2);r.s0=blend(big,r.s0,t.s0);r.s1=blend(big,r.s1,t.s1);r.s2=blend(big,r.s2,t.s2); }
  return r; }
static const V TH_[1]={V(0.)};
// over intervals: |C2^(j)|<=1/((j+1)(j+2)), |S1^(j)|<=1/(j+1)
FI V addr(V v,V r){return v+pm(r.u);}
FI CS csV(V x){ D8 m=midp(x),wd=radp(x,m); V w(wd,wd),w2=w*w; CS r=csP(m); CS o;
  o.c0=meet(addr(r.c0,mag(r.c1)*w+mulp(w2,.0417)),V(0.,.5)); o.c1=addr(r.c1,mag(r.c2)*w+mulp(w2,.0251)); o.c2=addr(r.c2,mulp(w,.0501)); // 1/24, 1/40, 1/20
  o.s0=meet(addr(r.s0,mag(r.s1)*w+mulp(w2,.1667)),V(-1.,1.)); o.s1=addr(r.s1,mag(r.s2)*w+mulp(w2,.1251)); o.s2=addr(r.s2,mulp(w,.2501)); return o; } // 1/6, 1/8, 1/4
