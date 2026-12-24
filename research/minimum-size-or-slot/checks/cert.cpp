// Interval certificate over ALL food levels for A=infinity. Scaled: y=x/f, d=1-xb/f, mh=m/f, Bh=1/(r f^4), Q=q/f, Y=(1-z)Q.
// For each cell of f it proves: pattern of the optimal rule for every f in the cell, and an enclosure of Q.
// Parameters are read as decimal strings and enclosed. usage: cert k phi m xb r h cells [f_lo f_hi]
#include "dual.hpp"
#include <cstdio>
#include <cstdlib>
#include <map>
struct I{double a,b;I(double x=0):a(x),b(x){}I(double x,double y):a(x),b(y){}};
static double dn(double x){return nextafter(x,-INFINITY);} static double up(double x){return nextafter(x,INFINITY);}
I operator+(I x,I y){return I(dn(x.a+y.a),up(x.b+y.b));} I operator-(I x,I y){return I(dn(x.a-y.b),up(x.b-y.a));} I operator-(I x){return I(-x.b,-x.a);}
I operator*(I x,I y){double p[4]={x.a*y.a,x.a*y.b,x.b*y.a,x.b*y.b};return I(dn(*min_element(p,p+4)),up(*max_element(p,p+4)));}
I operator/(I x,I y){if(y.a<=0&&y.b>=0){fprintf(stderr,"div0\n");exit(3);}double p[4]={x.a/y.a,x.a/y.b,x.b/y.a,x.b/y.b};return I(dn(*min_element(p,p+4)),up(*max_element(p,p+4)));}
// exp and log come from the C library.  Every value is widened by a relative 1e-12 (thousands of units in the last place, plus 1e-300 near zero).
// So the only thing assumed about the library is that its relative error is below 1e-12.  checks/libm_margin.cpp tests this on random points.
static double wd(double v,int s){double e=fabs(v)*1e-12+1e-300;return s>0?up(v+e):dn(v-e);}
I ex(I x){return I(max(0.,wd(exp(x.a),-1)),wd(exp(x.b),1));}
I lg(I x){if(x.a<=0){fprintf(stderr,"log\n");exit(3);}return I(wd(log(x.a),-1),wd(log(x.b),1));}
I hull(I x,I y){return I(min(x.a,y.a),max(x.b,y.b));} bool pos(I x){return x.a>0;} bool neg(I x){return x.b<0;}
// Interval ends are rounded outwards for printing (d decimals), so a printed interval contains the computed one.
static double pl(double v,double d){return (floor(v*d)-(floor(v*d)/d>v))/d;} static double pu(double v,double d){return (ceil(v*d)+(ceil(v*d)/d<v))/d;}
I dec(const char*s){double v=atof(s);return I(dn(v),up(v));}
I k,phi,M,XB,r,h; double kd,pd,md,xd,rd,hd;
struct G4{I g[4];}; G4 cu(I d,I c3,I c2){G4 G;G.g[0]=c3+c2;G.g[1]=-(I(3)*c3+I(2)*c2)*d;G.g[2]=(I(3)*c3+c2)*d*d;G.g[3]=-c3*d*d*d;return G;}
I prt4(const G4&G,I u,I a){I s=0;for(int j=0;j<4;j++)s=s+G.g[j]*ex(-I(j)*k*a)/(I(1)+u+I(j)*k);return s;}
// int_a^b e^{-c t} poly dt, b may be infinite (binf)
I itg(const G4&G,I c,I a,I b,bool binf){I s=0;for(int j=0;j<4;j++){I e=c+I(j)*k;I v=ex(-e*a);if(!binf)v=v-ex(-e*b);s=s+G.g[j]*v/e;}return s;}
struct Out{bool ok;string pat;I H,R,E;};
struct Cell{I d,mh,Bh,am;};
Cell mk(double fa,double fb){I f(fa,fb);Cell c;c.d=I(1)-XB/f;c.mh=M/f;c.Bh=I(1)/(r*f*f*f*f);c.am=lg(c.d/(I(1)-c.mh))/k;return c;}
// structure-checked evaluation for all (p,Q,f) in the boxes; guess = float switch ages
int WHY=0;
Out ev(const Cell&C,I p,I Q,const vector<double>&g,const string&pt,double w0){ Out o;o.ok=false;o.pat=pt; I K=I(1)+I(3)*k;
  G4 Y3=cu(C.d,1,0),Y2=cu(C.d,0,1); struct L{I c3,c2;}; L J{K,Q-I(3)*k},A{K-p,Q-I(3)*k}; auto prt=[&](const L&l,I u,I a){return l.c3*prt4(Y3,u,a)+l.c2*prt4(Y2,u,a);}; I ys=(I(3)*k-Q)/K; auto y=[&](I a){return I(1)-C.d*ex(-k*a);};
  auto GJ=[&](I a){return K*y(a)+Q-I(3)*k;}; I am=C.am; I Gm=(K-p)*C.mh+Q-I(3)*k,Ginf=I(1)-p+Q;
  // e^{-(1+u)a}*part(a), mean-value form; its derivative is -y^2 G e^{-(1+u)a}. Left of a zero z of s: s(a)=part(a)-KK(z)e^{(1+u)a}, exactly.
  auto KK=[&](const L&l,I u,I a)->I{ I c=I(1)+u,n=prt(l,u,a)*ex(-c*a); I m(.5*(a.a+a.b)); I ya=y(a); I v=prt(l,u,m)*ex(-c*m)-(a-m)*ya*ya*(l.c3*ya+l.c2)*ex(-c*a); return I(max(n.a,v.a),min(n.b,v.b));};
  // bracket the unique zero of func near a0 : sign sL just left, -sL just right
  auto br=[&](auto F,double a0,int sL,I&z)->bool{for(double w=w0;w<.3;w*=2){double l=max(0.,a0-w),u=a0+w;I a=F(I(l)),b=F(I(u)); if((sL>0?pos(a):neg(a))&&(sL>0?neg(b):pos(b))){z=I(l,u);return true;}}return false;};
  vector<I> br_;I s0; vector<int>u; vector<I> sv; int n=g.size();
  if(pt=="01"&&g[0]>=am.b){ if(!pos(Ginf)){WHY=1;return o;} I a3; if(!(pos(K-p)||pos(Gm))){WHY=2;return o;} // slope>=0: G is -+ or +
    if(!br([&](I a){return prt(A,phi,a);},g[0],-1,a3)||a3.a<am.b){WHY=3;return o;}
    I e3=prt(A,phi,a3); sv={e3}; I c0=KK(A,0,a3); auto sA=[&](I a){return prt(A,0,a)-c0*ex(a);}; I sm=sA(am); if(!neg(sm)){WHY=4;return o;}
    I cj=sm-prt(J,0,am); auto sJ=[&](I a){return prt(J,0,a)+cj*ex(a-am);}; // u=0
    I ybirth=I(1)-C.d; if(pos(C.mh-ys)||!pos(ys-C.mh)){ if(neg(ys-ybirth)){ if(!neg(sJ(I(0))))return o;} else if(ys.a>ybirth.b){I as=lg(C.d/(I(1)-ys))/k; if(!neg(sJ(as)))return o;} else return o;}
    s0=sJ(I(0)); br_={a3};u={0,1}; }
  else if(pt=="01"&&g[0]<am.a){ if(!pos(Ginf)||!pos(K-p)){WHY=5;return o;} I sm=prt(A,phi,am); if(!pos(sm)){WHY=6;return o;} // W>0 on adults
    I cj=sm-prt(J,phi,am); auto s1=[&](I a){return prt(J,phi,a)+cj*ex((I(1)+phi)*(a-am));}; I ac; if(!br(s1,g[0],-1,ac)){WHY=7;return o;} if(!neg(GJ(I(ac.b)))){WHY=8;return o;}
    I e1=s1(ac); sv={e1}; I c=KK(J,0,ac); s0=prt(J,0,I(0))-c; br_={ac};u={0,1}; }
  else if(pt=="010"||pt=="0101"){ I sm,a3,e3; if(!neg(Gm)){WHY=9;return o;}
    if(pt=="010"){ if(!neg(Ginf)){WHY=10;return o;} sm=prt(A,0,am); if(!neg(sm))return o;} // G<0 on all adults
    else { if(!pos(Ginf)){WHY=11;return o;} if(!br([&](I a){return prt(A,phi,a);},g[2],-1,a3)||a3.a<am.b){WHY=12;return o;} e3=prt(A,phi,a3); I c0=KK(A,0,a3); sm=prt(A,0,am)-c0*ex(am); if(!neg(sm))return o;}
    I cj=sm-prt(J,0,am); I a2; if(!br([&](I a){return prt(J,0,a)+cj*ex(a-am);},g[1],1,a2)){WHY=13;return o;} if(a2.b>am.a){WHY=14;return o;} if(!pos(GJ(I(a2.a)))){WHY=15;return o;}
    I e2=prt(J,0,a2)+cj*ex(a2-am); I c2=KK(J,phi,a2); I a1; if(!br([&](I a){return prt(J,phi,a)-c2*ex((I(1)+phi)*a);},g[0],-1,a1)){WHY=16;return o;} if(!neg(GJ(I(a1.b)))||a1.b>=a2.a){WHY=17;return o;}
    I e1=prt(J,phi,a1)-c2*ex((I(1)+phi)*a1); I c1=KK(J,0,a1); sv={e1,e2}; if(pt=="0101")sv.push_back(e3); s0=prt(J,0,I(0))-c1; if(!neg(s0)){WHY=18;return o;} br_={a1,a2};u={0,1,0}; if(pt=="0101"){br_.push_back(a3);u.push_back(1);} }
  else {WHY=19;return o;}
  if(!neg(s0)){WHY=20;return o;}
  // integrals S(a)=e^{-(1+u)a-acc} for switch ages t
  auto ints=[&](const vector<I>&t,I&R,I&E,I&Y)->bool{ I acc=0;R=0;E=0;Y=0; for(size_t i=0;i<u.size();i++){I lo=i?t[i-1]:I(0);bool inf=i+1==u.size();I hi=inf?I(0):t[i];I c=I(1)+I(u[i])*phi; if(i)acc=acc+(I(u[i-1])-I(u[i]))*phi*lo; I e=ex(-acc);
    E=E+e*itg(Y2,c,lo,hi,inf); if(u[i])Y=Y+phi*e*itg(Y3,c,lo,hi,inf); if(inf||hi.b>am.a){ bool lj=(i==0||lo.b<=am.a); if(!lj&&!(lo.a>=am.b))return false; if(!inf&&!(hi.a>=am.b))return false; R=R+e*itg(Y3,c,lj?am:lo,hi,inf);} } return true;};
  I Yd; if(!ints(br_,o.R,o.E,Yd)){WHY=21;return o;}
  // value of a newborn: payoff at the midpoint switch ages + mean-value correction (dV/dt_i = +-phi S(t_i) s(t_i))
  vector<I> mid; for(auto&z:br_)mid.push_back(I(.5*(z.a+z.b))); I Rm,Em,Ym; if(!ints(mid,Rm,Em,Ym)){WHY=22;return o;} o.H=Ym+p*(Rm-C.Bh)-Q*Em; // this is H-p*Bh
  for(size_t i=0;i<br_.size();i++){I z=br_[i]; double hw=up(max(z.b-mid[i].a,mid[i].a-z.a)), mg=max(fabs(sv[i].a),fabs(sv[i].b)); I cor=phi*ex(I(-z.a))*I(mg)*I(hw); o.H=o.H+I(0,cor.b);} // optimum is a maximum: correction >=0
  o.ok=true;return o;}
int main(int c,char**v){ if(c<8){fputs("usage: cert k phi m xb r h cells [f_lo f_hi | f values if cells=0]\n",stderr);return 64;} k=dec(v[1]);phi=dec(v[2]);M=dec(v[3]);XB=dec(v[4]);r=dec(v[5]);h=dec(v[6]);int N=atoi(v[7]);
  kd=atof(v[1]);pd=atof(v[2]);md=atof(v[3]);xd=atof(v[4]);rd=atof(v[5]);hd=atof(v[6]); Par P{kd,pd,md,xd,0};
  double f1=1/(1+hd),lo=md,hi=f1; if(rho(P,rd,f1)<=1){puts("not viable");return 2;} for(int i=0;i<90;i++){double z=.5*(lo+hi);if(rho(P,rd,z)>1)hi=z;else lo=z;} double f0=lo; // below f0 no population: proved by intervals before the scan
  Best B=best(P,rd,hd,200); printf("float optimum f=%.8f Y=%.9f pat=%s; range f0=%.6f f1=%.6f\n",B.f,B.Y,pat(B.S).c_str(),f0,f1);
  auto zz=[&](I f){return I(1)-h*f/(I(1)-f);};
  auto cell=[&](double fa,double fb,I&Qo,string&pt)->bool{ double fm=.5*(fa+fb),p,q;Sol S;q=fixedf(P,fm,rd*fm,p,S);if(isnan(q))return false;q/=fm;pt=pat(S);Cell C=mk(fa,fb);
    for(double dp:{1e-4,1e-5,1e-3,1e-6,1e-7,1e-2}){dp*=1+p; bool good=true; double ql[3],qh[3]; I slope;
      // q(p):=root of H(p,q)=pB is convex, q'(p)=(R-B)/E; optimal Q(f)=min_p q(p), attained at the p with R=B.
      for(int s=0;s<3&&good;s++){ double p1=s==0?p-dp:s==1?p+dp:p; double q0=q;Sol T; for(int it=0;it<100;it++){T=eval(P,fm,p1,q0*fm);double nq=q0+(T.H/fm/fm/fm-p1/(rd*pow(fm,4)))/(T.E/fm/fm);if(fabs(nq-q0)<1e-14)break;q0=nq;}
        I PP(p1); string tp=pat(T); double e;
        for(e=1e-8;e<.05;e*=2){ Out a=ev(C,PP,I(q0-e),T.sw,tp,1e-7),b=ev(C,PP,I(q0+e),T.sw,tp,1e-7); if(a.ok&&b.ok&&pos(a.H)&&neg(b.H)){ql[s]=q0-e;qh[s]=q0+e;break;} } if(e>=.05){good=false;break;}
        if(s<2){Out a=ev(C,PP,I(ql[s],qh[s]),T.sw,tp,1e-7); I D=a.R-C.Bh; if(getenv("TR2"))fprintf(stderr," w%g dp%g s%d e%g ok%d why%d D[%g,%g]\n",fb-fa,dp,s,qh[s]-ql[s],a.ok,WHY,D.a,D.b); if(!a.ok||!(s==0?neg(D):pos(D)))good=false; else if(s==0)slope=D/a.E;}
        else { qh[2]=min(qh[2],min(qh[0],qh[1])); ql[2]=(I(ql[0])+slope*I(2)*I(up(dp))).a; Out a=ev(C,I(dn(p-dp),up(p+dp)),I(ql[2],qh[2]),S.sw,pt,1e-7); if(getenv("TR2"))fprintf(stderr,"  wide dp%g Q[%.9f,%.9f] ok%d why%d\n",dp,ql[2],qh[2],a.ok,WHY); if(!a.ok)good=false;} }
      if(good){Qo=I(ql[2],qh[2]);return true;} } return false;};
  auto ubound=[&](double fa,double fb,double&Qu)->bool{ double fm=.5*(fa+fb),p,q;Sol S;q=fixedf(P,fm,rd*fm,p,S);if(isnan(q)){p=0;q=0;} else q/=fm; Cell C=mk(fa,fb); Qu=1e9; // nan: no float optimum here (end of feasible range); any p>=0 still gives a bound
    for(double dp:{0.,1e-3,-1e-3,1e-2,-1e-2,3e-2,-3e-2,.1,.3,1.}){ double p1=p+dp*(1+p); if(p1<0)continue; double q0=q;Sol T; for(int it=0;it<100;it++){T=eval(P,fm,p1,q0*fm);double nq=q0+(T.H/fm/fm/fm-p1/(rd*pow(fm,4)))/(T.E/fm/fm);if(fabs(nq-q0)<1e-14)break;q0=nq;}
      for(double e=1e-8;e<.1;e*=2){ if(q0+e>=Qu)break; Out b=ev(C,I(p1),I(q0+e),T.sw,pat(T),1e-7); if(b.ok&&neg(b.H)){Qu=q0+e;break;} }
      if(Qu<1e8&&dp==0)return true; }
    return Qu<1e8;};
  if(N==0){ int bad=c<9; for(int i=8;i<c;i++){I Q;string pt;double f=atof(v[i]);bool ok=cell(f,f,Q,pt);I Y=zz(I(f))*Q;printf("best yield at f=%.6f in [%.9f,%.9f] pattern %s %s\n",f,pl(Y.a,1e9),pu(Y.b,1e9),pt.c_str(),ok?"proved":"FAILED"); if(!ok)bad=1;} return bad?2:0; } // point mode: cells=0, then food values
  // lower bound for the best yield
  I Qb;string pb; double w=1e-9; if(!cell(B.f-w,B.f+w,Qb,pb)){printf("FAIL at optimum why %d\n",WHY);return 2;} I Y0=zz(I(B.f-w,B.f+w))*Qb; printf("Y at optimum in [%.9f,%.9f] pattern %s\n",pl(Y0.a,1e9),pu(Y0.b,1e9),pb.c_str());
  double a=c>9?atof(v[8]):f0*(1-1e-9),z=c>9?atof(v[9]):f1; map<string,int>cnt; int fail=0; double jl=9,jh=-9; map<string,pair<double,double>>rg; int env=0; 
  // walk down from the right; cells proved directly, or by the envelope Q-bound at the right end point
  double step=(z-a)/N,fb=z; 
  { // right end: Y <= (1-z) * 3k (1 + ...) not used; start where 1-z is small: use Q bound at fb' slightly right is infeasible, so use crude bound Q<=3k+xb^3 r f1 (Lemma 3 with E>=R/f; the xb term is 0 in every scan here)
    I crude=I(3)*k+XB*XB*XB*r*I(f1); double t=f1; while(t>a){double n=t-step/40; if(!((zz(I(n,n))*crude).b<Y0.a))break; t=n;} fb=t; {double t=fb; while(t>a){double n=t-step/40;Cell C=mk(n,n); I full=itg(cu(C.d,1,0),I(1)+phi,C.am,I(0),true); if(!pos(full-C.Bh))break; t=n;} if(t<fb)printf("f>=%.6f infeasible: births exceed 1 even under full fishing\n",t); fb=t;} printf("crude bound covers f>=%.6f\n",fb);}
  // no unfished stock at the start a of the scan, hence none below it (births increase with f)
  {Cell C=mk(a,a); if(c<=9&&!neg(itg(cu(C.d,1,0),I(1),C.am,I(0),true)-C.Bh)){puts("f0 not proved");return 2;}}
  long nc=0; double st=step; while(fb>a){ double fa=max(a,fb-st); nc++; I Q;string pt; double Qu; bool below=false,ok=false;
    if(getenv("TR")&&nc%200==0)fprintf(stderr,"%ld fb %.8f st %g env %d why %d\n",nc,fb,st,env,WHY);
    {Cell C=mk(fa,fa); if(pos(itg(cu(C.d,1,0),I(1)+phi,C.am,I(0),true)-C.Bh)){fb=fa;st=min(step,st*2);continue;}} // whole cell infeasible (births increase with f)
    // envelope: a rule feasible at f, used at f2>=f, has births >= the need at f2, catch no smaller, food at most (f2/f)^2 times larger.
    // The power 3 below (2 from food, 1 from Q=q/f) rests on this argument, not on a test: this program cannot tell it from a smaller power.
    // (For xb=0 the scaled best yield Q itself increases with f, proof.md Lemma 5, so power 0 would even be true there.)
    // So with p>=0 and H(p,Q)<p*Bh at the single point f2: Q(f)<=Q*(f2/f)^3 for f<=f2.  Y(f)<=(1-z(fa))*Q*(f2/fa)^3 on [fa,fb].
    double f2=fb,Q2=0; bool have=false; for(double t:{0.,1e-7,1e-6,1e-5,1e-4}){f2=fb+t; if(f2<f1&&ubound(f2,f2,Q2)){have=true;break;}}
    if(have)for(double w=fb-fa;w>2e-7;w*=.5){ double g=max(a,fb-w); I rr=I(f2)/I(g); I Y=zz(I(g,fb))*I(Q2)*rr*rr*rr; if(Y.b<Y0.a){below=true;env++;fa=g;st=w;break;} }
    if(!below){ for(double w:{8e-6,4e-6,2e-6,1e-6,5e-7,1e-7,1e-8}){ fa=max(a,fb-w); if(cell(fa,fb,Q,pt)){ok=true;if((zz(I(fa,fb))*Q).b<Y0.a)below=true;break;} } st=step; }
    if(ok||below){ if(!below){jl=min(jl,fa);jh=max(jh,fb);cnt[pt]++; auto it=rg.find(pt); if(it==rg.end())rg[pt]={fa,fb};else it->second.first=fa;} fb=fa; if(st<step)st*=4; if(st>step)st=step;}
    else { fail++;printf("UNRESOLVED [%.9f,%.9f] %s why %d\n",fa,fb,pt.c_str(),WHY);fb=fa; if(fail>5)break; } }
  printf("cells %ld, of which %d excluded by weak duality ; f that can be optimal lies in [%.6f,%.6f]; patterns there:",nc,env,pl(jl,1e6),pu(jh,1e6));for(auto&x:cnt)printf(" %s(%d cells, f in [%.6f,%.6f])",x.first.c_str(),x.second,pl(rg[x.first].first,1e6),pu(rg[x.first].second,1e6));
  printf("  RESULT %s\n",fail?"INCOMPLETE":"CERTIFIED"); return fail?2:0;}
