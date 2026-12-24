// Upper bound for the second derivative of Y_0 in w=uv (sum sg=u+v fixed), and the test Y_ww < 8x^2/s2^3
#pragma once
#include "loc.h" // see shoes-every-n.md, Section 5a
struct Fac{ std::vector<I> r; Fac(){r.resize(4000); for(int i=1;i<4000;i++) r[i]=I(1.0)/I((D)i);} I rec(int i){return r[i];} };
// returns ratio upper bound Y_ww^+ s2^3/(8x^2) on x in X, s=sg/q-2/n in S, theta<=th
inline D ratioC(int n,I X,I S,D th,int Mcap){ static Fac F;
  I q=I(1.0)-X, one(1.0), nn((D)n); int Nr=n-2; I sg=q*(I(2.0)/nn+S), Ap=one-sg; I g(0.0),nu(1.0),bp(0.0),bpl(0.0);
  if(n==2){ sg=q; Ap=X; }
  else { sg=pos(sg); g=q*(I((D)Nr)/nn-S); if(!(g.lo()>0)) return 1e9;
    I s2=sq(S); D v=((I(th)-one)/nn - s2*(I(.5)+one/I((D)Nr))).hi(); if(v<0) return 0; // empty box
    I V=I(0.0,v)*sq(q/g); I iN=one/I((D)Nr), Vh(V.hi()); I ne=(iN*iN+I(3.0)*Vh*iN+Vh*isqrt(Vh))/(iN+Vh); nu=I(std::min(ne.hi(),1.0)); bpl=I(iN.lo()); bp=I(std::min((iN+Vh).hi(),1.0)); if(Nr==1){nu=one;bp=one;bpl=one;} }
  I w(0.0,(sq(sg)*I(.25)).hi()); w=I(w.hi()); I sh(sg.hi());
  int K=(int)(45/X.lo())+5, M=std::min(K+1,Mcap);
  std::vector<I> ps(M+2),pw(M+2); ps[0]=pw[0]=one; for(int i=1;i<=M+1;i++){ps[i]=ps[i-1]*sh; pw[i]=pw[i-1]*w;}
  std::vector<std::vector<I>> N2(M+1,std::vector<I>(M+1,I(0.0)));  // N2 = bound for second w-derivative of N_ab
  for(int a=1;a<=M;a++)for(int b=1;b<=M;b++){ int m=std::min(a,b),i=std::abs(a-b); I t(0.0); if(m>=2) t=I((D)(m*(m-1)))*pw[m-2]*ps[i]*I(i==0?2.0:1.0); if(i>=4&&(m>=2||i>=7)) t=t+I((D)(i*(i-3)))*pw[m]*ps[i-4]; N2[a][b]=t; }
  // tables over b' : hb=(1-(1-nu)^b')/nu , gb=g^b', wb=max mean of w
  std::vector<I> hb(K+1),gb(K+1),cb(K+1),Aa(K+2),ea(K+2); I p1(1.0),p2(1.0),p3(1.0); I onb=pos(one-nu),b1=pos(one-bp);
  for(int b=0;b<=K;b++){ gb[b]=p1; hb[b]=pos(one-p2)/nu; cb[b]=(n==2)?I(0.0):pos(g*p3); p1=p1*g; p2=p2*onb; p3=p3*b1; } // g-wbar=g(1-bp)^b
  p1=one; I rt=expm(nu*g/Ap); p2=one; for(int a=0;a<=K+1;a++){ Aa[a]=p1; ea[a]=pos(one-p2)/nu; p1=p1*Ap; p2=p2*rt; }
  auto om=[&](int a,int b)->D{ if(a<=0) return 0; if(n==2) return b==0?Aa[a].hi():0; I e=(b==0)?one:expm(I((bpl*hb[b]*ea[a]).lo())); I r=gb[b]*(Aa[a]*I(e.hi())-I(ipow(cb[b],a).lo())); return std::max(r.hi(),0.0); };
  I tot(0.0);
  std::vector<D> o0(M+1);
  for(int k=1;k<=K;k++){ I bk(1.0); I row(0.0); int Mk=std::min(M,k);
    for(int b=1;b<=Mk;b++){ bk=bk*I((D)(k-b+1))*F.rec(b); I a1(1.0),a0(1.0),r(0.0); if(n==2&&b<k) continue;
      for(int a=1;a<=std::min(M,k+1);a++){ a1=a1*I((D)(k+2-a))*F.rec(a); a0=(a<=k)?a0*I((D)(k+1-a))*F.rec(a):I(0.0); if(N2[a][b].h==0) continue;
        r=r+N2[a][b]*(a1*I(om(k+1-a,k-b))+a0*I(a<=k?om(k-a,k-b):0.0)); }
      row=row+bk*r; }
    tot=tot+row;
    if(M<K+1){ I A2=one+sh,G2=I((q+sg).hi()); D k1=k+1; I T=I(k1*k1)*I(k1*k1)*(I(2.0)+I(0.1))*ipow(A2,k+1)*ipow(I(std::max(G2.hi(),0.0)),std::max(k-4,0)); tot=tot+T*I(std::ldexp(1.0,-(M-2))); }
  }
  I Kt((D)(K+2)); I r=ipow(I((D)(K+3))/Kt,4)*q; if(r.hi()>=1) return 1e9; I tail=I(3.0)*ipow(Kt,4)*ipow(q,K-3)/(one-r); tot=tot+tail;
  I s2=sq(X)+sq(q)*I(th)/nn; I R=I(tot.hi())*X*s2*s2*s2/(I(8.0)*sq(X)); return R.hi(); }
