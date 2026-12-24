// d_n = lower bound of D(p(n,x0)); window [xl,xr] and theta with X-Y(x,theta/n)<d_n for all x, X-Y(x,1/n)<d_n off the window
#pragma once
#include "iv.h"
#include <functional>
// lower bound of Y(x,beta), Lemma S4(i) (all terms >=0, so cutting is allowed)
inline D Ylow(D x,I beta){ I X(x),q=I(1.0)-X,b=pos(I(1.0)-beta),bk(1.0),qk(1.0); D s=0; // s = minus the lower sum (upward)
  int K=(int)(30/x)+3; 
  for(int k=0;k<K;k++){ I u=q*bk,a=X+u; I t=qk*((I(1.0)+a)*ipow(a,k)-(I(1.0)+u)*ipow(u,k)); s+=-std::max(t.lo(),0.0); bk=bk*b; qk=qk*q; if(qk.h<1e-12) break; }
  return (X*I(-s)).lo(); }
inline I Xof(D x,I beta){ I X(x),q=I(1.0)-X; return sq(X)/(sq(X)+sq(q)*beta); }
// D(p(n,x)) lower bound, by the number d of different ordinary colours among k right draws
inline D Dunif(int n,D x){ I X(x),q=I(1.0)-X,u=q/I((D)n); int K=(int)(34/x)+3,J=std::min(n,K); std::vector<I> P(J+2),N(J+2); P[0]=I(1.0);
  I qk(1.0),S(0.0),drop(0.0); int lo=0;
  for(int k=0;k<K;k++){ int hi=std::min(k,J); I T(0.0);
    for(int d=lo;d<=hi;d++){ I w=u*I((D)d),A=pos(I(1.0)-w),C=pos(q-w); if(d==n) C=I(0.0); T=T+P[d]*(ipow(A,k)*(I(1.0)+A)-ipow(C,k)*(I(1.0)+C)); }
    S=S+qk*(T+drop*I(0.0,2.0)); 
    for(int d=lo;d<=std::min(hi+1,J);d++){ I v(0.0); if(d<=hi) v=P[d]*I((D)d)/I((D)n); if(d>lo) v=v+P[d-1]*I((D)(n-d+1))/I((D)n); N[d]=v; }
    for(int d=lo;d<=std::min(hi+1,J);d++) P[d]=N[d];
    while(lo<std::min(k+1,J)&&P[lo].h<1e-16){ drop=drop+P[lo]; P[lo]=I(0.0); lo++; }
    qk=qk*q; }
  I tail=I(0.0,2.0)*qk/X; I Y=X*(S+tail); return (Xof(x,I(1.0)/I((D)n))-Y).lo(); }
inline D Dunif_best(int n,D&x0){ // golden section on the bound itself (any x is legitimate)
  D c=1.56224/(1+1.56224/std::sqrt((D)n)); D a=0.9*c/std::sqrt((D)n),b=std::min(1.1*c/std::sqrt((D)n)*(1+.5/std::sqrt((D)n)),.95); if(n<20){a*=.8;b=std::min(b*1.2,.95);}
  const D g=.6180339887; D x1=b-g*(b-a),x2=a+g*(b-a),f1=Dunif(n,x1),f2=Dunif(n,x2);
  for(int i=0;i<14;i++){ if(f1>f2){b=x2;x2=x1;f2=f1;x1=b-g*(b-a);f1=Dunif(n,x1);} else {a=x1;x1=x2;f1=f2;x2=a+g*(b-a);f2=Dunif(n,x2);} }
  if(f1>f2){x0=x1;return f1;} x0=x2; return f2; }
struct CC{ D c1,c2,th; };               // for c in [c1,c2] every beta > th/n is excluded
struct Loc{ D d,x0,xl,xr,xt,th; long cells; std::vector<CC> cc; int n;
  // largest n*beta compatible with x in [xa,xb]; 0 if there is none (x/q=c sqrt(beta), beta>=1/n)
  D theta(D xa,D xb)const{ if(xb>=.999) return th; I N((D)n); D za=(I(xa)/(I(1.0)-I(xa))).lo(),zb=(I(xb)/(I(1.0)-I(xb))).hi(); D r=0;
    for(auto&k:cc){ if((I(k.c1)*isqrt(I(1.0)/N)).lo()>zb||(I(k.c2)*isqrt(I(k.th)/N)).hi()<za) continue; D t=(sq(I(zb)/I(k.c1))*N).hi(); r=std::max(r,std::max(1.0,std::min(k.th,t))); }
    return r; } };
// covers [from, to] going down or up with cells [x1,x2]: X(x2)-Y(x1)<d. returns the last point reached
inline bool cover(I beta,D d,D x2,D stop,D&reach,long&cnt,D minstep){ // downwards from x2 to stop
  D st=x2*.01; while(x2>stop){ I X2=Xof(x2,beta); if(X2.h<d){reach=0;return true;} bool ok=false;
    while(st>=minstep){ D x1=std::max(x2-st,stop); if(X2.h-Ylow(x1,beta)<d){ cnt++; x2=x1; st*=1.6; ok=true; break;} cnt++; st*=.5; }
    if(!ok){reach=x2;return false;} }
  reach=x2; return true; }
inline bool coverup(I beta,D d,D x1,D stop,D&reach,long&cnt,D minstep){ D st=(stop-x1)*.01;
  while(x1<stop){ D Y1=Ylow(x1,beta); if(1.0-Y1<d){reach=1;return true;} bool ok=false;
    while(st>=minstep){ D x2=std::min(x1+st,stop); cnt++; if(Xof(x2,beta).h-Y1<d){ x1=x2; st*=1.6; ok=true; break;} st*=.5; }
    if(!ok){reach=x1;return false;} }
  reach=x1; return true; }
inline Loc localise(int n,D rel){ Loc L; L.cells=0; L.d=Dunif_best(n,L.x0); I b1=I(1.0)/I((D)n); D r;
  // window: expand until both outer parts are covered
  D w=rel; for(;;w*=1.08){ L.xl=L.x0*(1-w); if(cover(b1,L.d,L.xl,0,r,L.cells,L.x0*w*1e-3)) break; if(w>1){L.xl=0;break;} }
  for(w=rel;;w*=1.08){ L.xr=std::min(L.x0*(1+w),.999); if(coverup(b1,L.d,L.xr,1,r,L.cells,L.x0*w*1e-3)) break; if(L.xr>=.999){L.xr=1;break;} }
  // theta, separately on cells of c=x/(q eps).  For fixed c the bound X-Y falls as eps grows (Lemma 4, certM), so c stays in the window [c1,c2] found at
  // beta=1/n, and if X-Y<d_n at (c,th/n) for all c of a cell then n*beta<th for all p with c in that cell.
  L.n=n; D c1,c2; { I N=isqrt(I((D)n)); c1=(I(L.xl)/(I(1.0)-I(L.xl))*N).lo(); c2=L.xr>=.999?7.0:(I(L.xr)/(I(1.0)-I(L.xr))*N).hi(); c1=std::max(c1,.2); }
  std::function<bool(D,D,D,int)> chk=[&](D a,D b,D th,int dep)->bool{ L.cells++; I e=isqrt(I(th)/I((D)n)),z=I(a)*e; D x=(z/(I(1.0)+z)).lo(); I X=sq(I(b))/(I(1.0)+sq(I(b)));
    if(X.h-Ylow(x,I(th)/I((D)n))<L.d) return true; if(dep==0) return false; D m=(a+b)/2; return chk(a,m,th,dep-1)&&chk(m,b,th,dep-1); };
  const int NC=32; L.th=1; L.xt=0; for(int k=0;k<NC;k++){ CC z{c1+(c2-c1)*k/NC,k==NC-1?c2:c1+(c2-c1)*(k+1)/NC,1}; for(D e=.004/std::sqrt((D)n);;e*=1.12){ z.th=1+e; if(z.th>=n){z.th=n;break;} if(chk(z.c1,z.c2,z.th,10)) break; }
    L.cc.push_back(z); L.th=std::max(L.th,z.th); I y=I(z.c2)*isqrt(I(z.th)/I((D)n)); L.xt=std::max(L.xt,std::min(1.0,(y/(I(1.0)+y)).hi())); }
  return L; }
