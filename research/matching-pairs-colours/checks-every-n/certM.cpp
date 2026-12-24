// For fixed c, Y(x,beta) increases in s=log(eps), eps=sqrt(beta), x/q=c*eps.  Boxes in (s,r), r=log c; second-order jets, mean value form:
// Y_s(box) >= Y_s(centre) - |Y_ss| ds - |Y_sr| dr.    usage: certM eps0 eps1 c0 c1
#include "iv.h"
#include <vector>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
struct J{ I v,s,r,ss,sr; };
static inline J operator+(const J&a,const J&b){ return {a.v+b.v,a.s+b.s,a.r+b.r,a.ss+b.ss,a.sr+b.sr}; }
static inline J operator-(const J&a,const J&b){ return {a.v-b.v,a.s-b.s,a.r-b.r,a.ss-b.ss,a.sr-b.sr}; }
static inline J operator*(const J&a,const J&b){ return {a.v*b.v,a.s*b.v+a.v*b.s,a.r*b.v+a.v*b.r,a.ss*b.v+I(2.0)*a.s*b.s+a.v*b.ss,a.sr*b.v+a.s*b.r+a.r*b.s+a.v*b.sr}; }
static J jp(J a,int k){ J r{I(1.0),I(0.0),I(0.0),I(0.0),I(0.0)}; while(k){ if(k&1) r=r*a; k>>=1; if(k) a=a*a; } return r; }
static J Yjet(I c,I e){ I one(1.0),z=c*e,q=one/(one+z),x=z*q,o(0.0); I d=x*q,dd=d*(q-x),be=e*e; J X{x,d,d,dd,dd},Q{q,o-d,o-d,o-dd,o-dd},B{pos(one-be),o-I(2.0)*be,o,o-I(4.0)*be,o},O{one,o,o,o,o};
  J S{o,o,o,o,o},qk=O,bk=O; int K=(int)(70/x.lo())+3;
  for(int k=0;k<K;k++){ J u=Q*bk,a=X+u; S=S+qk*((O+a)*jp(a,k)-(O+u)*jp(u,k)); qk=qk*Q; bk=bk*B; }
  // tail: every component of a term is at most 100 k^4 q^k in size
  I Kt((D)K); I tl=I(-1.0,1.0)*I(200.0)*Kt*Kt*Kt*Kt*ipow(q,K)/x; J t{tl,tl,tl,tl,tl}; return X*(S+t); }
int main(int argc,char**v){ Up up; if(argc!=5||!(num(v[1])>0&&num(v[2])>num(v[1])&&num(v[2])<=1&&num(v[3])>0&&num(v[4])>num(v[3]))){fprintf(stderr,"usage: certM eps0 eps1 c0 c1\n");return 2;} D s0=std::log(atof(v[1])),s1=std::log(atof(v[2])),r0=std::log(atof(v[3])),r1=std::log(atof(v[4])); struct Bx{D a,b,c,d;}; std::vector<Bx> Q; D h=.1; int ns=(int)((s1-s0)/h)+1,nr=(int)((r1-r0)/h)+1;
  for(int i=0;i<ns;i++)for(int j=0;j<nr;j++) Q.push_back({s0+(s1-s0)*i/ns,s0+(s1-s0)*(i+1)/ns,r0+(r1-r0)*j/nr,r0+(r1-r0)*(j+1)/nr}); long nb=0; D worst=9;
  auto ex=[](D a,D b){ return I(std::exp(a)*(1-1e-12),std::exp(b)*(1+1e-12)); };
  while(!Q.empty()){ Bx z=Q.back();Q.pop_back(); nb++; D sm=(z.a+z.b)/2,rm=(z.c+z.d)/2,ds=(z.b-z.a)/2*(1+1e-9)+1e-11,dr=(z.d-z.c)/2*(1+1e-9)+1e-11;
    I E=ex(z.a,z.b); if(E.hi()>1) E=I(E.lo(),1.0); J m=Yjet(ex(rm,rm),ex(sm,sm)); if(!(m.s.lo()>0)){ printf("FAIL centre eps %g c %g Y_s>=%g\n",std::exp(sm),std::exp(rm),m.s.lo()); return 1; }
    J b=Yjet(ex(z.c,z.d),E); D A=std::max(std::fabs(b.ss.lo()),std::fabs(b.ss.hi())),C=std::max(std::fabs(b.sr.lo()),std::fabs(b.sr.hi())); D lo=(m.s-I(A)*I(ds)-I(C)*I(dr)).lo(); if(lo>0){ worst=std::min(worst,lo/std::exp(sm)); continue; }
    if(nb>2000000||ds<1e-7){ puts("FAIL limit"); return 1; } if(A*ds>C*dr){ Q.push_back({z.a,sm,z.c,z.d});Q.push_back({sm,z.b,z.c,z.d}); } else { Q.push_back({z.a,z.b,z.c,rm});Q.push_back({z.a,z.b,rm,z.d}); } }
  printf("OK Y_s>0 on eps [%s,%s] c [%s,%s], boxes %ld, min bound/eps %.4f\n",v[1],v[2],v[3],v[4],nb,worst);
  return finish("certM",1,1,0); }
