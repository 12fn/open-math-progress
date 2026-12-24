// Second program, written by the AI session that refereed the computer part. It shares no code with small.cpp and large.cpp.
//   ver FAMILY [WIDTH VERBOSE FROM TO]    family 0..7: the lines of Table 2 (lam <= 3); family 10: the Gaussian kernel with b = 6 sqrt(lam), 3 <= lam <= 400.
// Families 8 and 9 belong to an earlier version of the proof with powers of cosines and are not used.
// Needs a processor with AVX-512.
// mode A (cells 0..7, 0<lam<=3): H=(C-p0)/lam, theta=alpha/lam in [0,1], y>=x0.   mode B (families 8,9, 3<=lam<=400): D=C-p0, theta=0, y>=0.
#include "eng.h"
#include <chrono>
#ifndef ND
#define ND 6
#endif
static V Pcc,dPcB; // (1-p0)/lam = sum_{n>=1} (-1)^{n+1} a_n lam^{n-1}, a_n=C(2n,n)/(2^n n!), 0<=lam<=3
static V an[70]; static void aninit(){ an[0]=V(1.);for(int n=1;n<70;n++)an[n]=an[n-1]*V(2.*n-1)/V((double)n*n);} // a_69 3^69 < 1e-30
static V Pser(double l){V c[66];for(int n=1;n<=66;n++)c[n-1]=n&1?an[n]:-an[n];return horner(c,65,V(l))+E1em(1e-18);}
static V dPser(double l){V c[66];for(int n=2;n<=66;n++)c[n-2]=mulp(n&1?an[n]:-an[n],n-1.);return horner(c,64,V(l))+E1em(1e-18);}
// Gaussian kernel: the part s>SEND of every integral used is below 1e-20 since exp(-b(s-1)^2) is below exp(-93) there
static FI V TAILS(){return E1em(1e-20);}
struct R{V H,Hl,Ht,Hy;};
static long nev=0;
template<int N> FI void add(V*r,const V*a,const V*b){for(int k=0;k<=N;k++)r[k]=a[k]+b[k];}
// one set of coefficient arrays for a side
template<int N,bool DR> FI void sideA(const Side&d,int ty,V g,V L,V th,V y,bool tail,V dl,V*P_,V*Pl,V*Pt,V*Py){
  V b=one()-th; V ps[N+1],p[N+1]; if(tail){for(int k=0;k<=N;k++)ps[k]=V(0.);if(ty>0)ps[0]=dl;} else psiy<N,DR?1:0>(d.Tt,g,y,ps,p,0);
  V G[N+1],Q[N+1],u[N+1];
  if(ty>0){ V D[N+1],GD[N+1],z[N+1]; for(int k=0;k<=N;k++){u[k]=b*d.psi1[k]+th*d.t22[k];z[k]=d.psi1[k]-ps[k];D[k]=b*z[k];} Qser<N>(L,u,G,Q); mul<N>(G,D,GD); for(int k=0;k<=N;k++)P_[k]=Q[k]-GD[k];
    if(DR){ V uG[N+1],Ql[N+1],X[N+1],e[N+1],eD[N+1]; mul<N>(u,G,uG);Qlser<N>(L,u,uG,Ql);mul<N>(uG,D,X);add<N>(Pl,Ql,X); for(int k=0;k<=N;k++)e[k]=d.t22[k]-d.psi1[k]; mul<N>(e,D,eD); for(int k=0;k<=N;k++)X[k]=z[k]+e[k]+L*eD[k]; mul<N>(G,X,Pt); if(!tail){mul<N>(G,p,Py);for(int k=0;k<=N;k++)Py[k]=b*Py[k];} } }
  else { for(int k=0;k<=N;k++)u[k]=b*ps[k]+th*d.kap[k]; Qser<N>(L,u,G,Q); for(int k=0;k<=N;k++)P_[k]=Q[k];
    if(DR){ V uG[N+1],X[N+1]; mul<N>(u,G,uG);Qlser<N>(L,u,uG,Pl); for(int k=0;k<=N;k++)X[k]=d.kap[k]-ps[k]; mul<N>(G,X,Pt); if(!tail){mul<N>(G,p,Py);for(int k=0;k<=N;k++)Py[k]=b*Py[k];} } } }
template<int N,bool DR> static void evA(V L,V th,V y,bool tail,R&o){ nev++; V z(0.); V H=z,Hl=z,Ht=z,Hy=z; V dl(0.); if(tail){V Y(y.l,y.l);dl=V(2.)/sq(Y);dl.l=dl.u;}
  for(const Grp&g:G_){ if(g.ty){ V a0[N+1],a1[N+1],a2[N+1],a3[N+1],b0[N+1],b1[N+1],b2[N+1],b3[N+1]; sideA<N,DR>(g.p,g.ty,g.g,L,th,y,tail,dl,a0,a1,a2,a3);sideA<N,DR>(g.r,g.ty,g.g,L,th,y,tail,dl,b0,b1,b2,b3);
      if(!DR)H=H-quad<N>(g.p.fC,a0,g.r.fC,b0,g.h); else { Hl=Hl-quad<N>(g.p.fB,a1,g.r.fB,b1,g.h)-quad<N>(g.p.fl,a0,g.r.fl,b0,g.h); Ht=Ht-quad<N>(g.p.fB,a2,g.r.fB,b2,g.h); if(!tail)Hy=Hy-quad<N>(g.p.fB,a3,g.r.fB,b3,g.h); } }
    else { V c0[3],c1[3],c2[3],c3[3],e0[3],e1[3],e2[3],e3[3]; sideA<2,DR>(g.r,1,g.g,L,th,y,tail,dl,c0,c1,c2,c3);sideA<2,DR>(g.r,-1,g.g,L,th,y,tail,dl,e0,e1,e2,e3); V w=mulp(g.h,4); // 2 * length
      if(!DR)H=H-w*g.m0C*hull(c0[0],e0[0]); else { Hl=Hl-w*(g.m0B*hull(c1[0],e1[0])+g.m0l*hull(c0[0],e0[0]));Ht=Ht-w*g.m0B*hull(c2[0],e2[0]);if(!tail)Hy=Hy-w*g.m0B*hull(c3[0],e3[0]); } } }
  if(!DR)o.H=hsum(H)+Pcc; else {o.Hl=hsum(Hl)+dPcB;o.Ht=hsum(Ht);o.Hy=hsum(Hy);} }
// window: W1 = H_yy at theta=0; W2 = H_theta; each as value at lam_c plus lam-derivative over the box
template<int N> static double win(int which,V th,V y){ nev++; V z(0.),A=z,B=z; for(const Grp&g:G_){ V X[2][N+1],Xl[2][N+1]; V mX[2],mXl[2];
    auto side=[&](const Side&d,int ty,V L,bool der,V*o){ V b=one()-th; V ps[N+1],p[N+1],pp[N+1],u[N+1],G[N+1],Y[N+1];
      if(which==1){ psiy<N,2>(d.Tt,g.g,y,ps,p,pp); if(ty>0){ const V*ph=der?d.phB:d.phC; mul<N>(ph,pp,o); if(der){mul<N>(d.psi1,o,Y);for(int k=0;k<=N;k++)o[k]=-Y[k];} }
        else { expser<N>(L,ps,G); V p2[N+1],W[N+1]; mul<N>(p,p,p2); for(int k=0;k<=N;k++)W[k]=pp[k]-L*p2[k]; if(!der)mul<N>(G,W,o); else { mul<N>(ps,W,Y); for(int k=0;k<=N;k++)Y[k]=-(Y[k]+p2[k]); mul<N>(G,Y,o);} } }
      else { psiy<N,0>(d.Tt,g.g,y,ps,0,0); if(ty>0){ V D[N+1],e[N+1],eD[N+1],W[N+1]; for(int k=0;k<=N;k++){u[k]=b*d.psi1[k]+th*d.t22[k];D[k]=b*(d.psi1[k]-ps[k]);e[k]=d.t22[k]-d.psi1[k];} mul<N>(e,D,eD); for(int k=0;k<=N;k++)W[k]=(d.t22[k]-ps[k])+L*eD[k]; expser<N>(L,u,G); if(!der)mul<N>(G,W,o); else {mul<N>(u,W,Y);for(int k=0;k<=N;k++)Y[k]=eD[k]-Y[k];mul<N>(G,Y,o);} }
        else { V W[N+1]; for(int k=0;k<=N;k++){u[k]=b*ps[k]+th*d.kap[k];W[k]=d.kap[k]-ps[k];} expser<N>(L,u,G); if(!der)mul<N>(G,W,o); else {mul<N>(u,W,Y);for(int k=0;k<=N;k++)Y[k]=-Y[k];mul<N>(G,Y,o);} } } };
    if(g.ty){ V a[N+1],r[N+1],al[N+1],rl[N+1],ab[N+1],rb[N+1]; side(g.p,g.ty,P.Lc,false,a);side(g.r,g.ty,P.Lc,false,r); A=A-quad<N>(g.p.fC,a,g.r.fC,r,g.h);
      side(g.p,g.ty,P.L,true,al);side(g.r,g.ty,P.L,true,rl); B=B-quad<N>(g.p.fB,al,g.r.fB,rl,g.h); 
      // f_l * W over the lam box
      side(g.p,g.ty,P.L,false,ab);side(g.r,g.ty,P.L,false,rb); 
      if(which==1&&g.ty>0){ V ps[N+1],p[N+1],pp[N+1]; psiy<N,2>(g.p.Tt,g.g,y,ps,p,pp);mul<N>(g.p.phB,pp,ab);psiy<N,2>(g.r.Tt,g.g,y,ps,p,pp);mul<N>(g.r.phB,pp,rb);} 
      B=B-quad<N>(g.p.fl,ab,g.r.fl,rb,g.h); }
    else { V c[2][N+1],e[2][N+1],q[2][N+1]; side(g.r,1,P.Lc,false,c[0]);side(g.r,-1,P.Lc,false,c[1]);side(g.r,1,P.L,true,e[0]);side(g.r,-1,P.L,true,e[1]);side(g.r,1,P.L,false,q[0]);side(g.r,-1,P.L,false,q[1]);
      if(which==1){V ps[N+1],p[N+1],pp[N+1];psiy<N,2>(g.r.Tt,g.g,y,ps,p,pp);mul<N>(g.r.phB,pp,q[0]);} V w=mulp(g.h,4); A=A-w*g.m0C*hull(c[0][0],c[1][0]); B=B-w*(g.m0B*hull(e[0][0],e[1][0])+g.m0l*hull(q[0][0],q[1][0])); } }
  if(F.gs){A=A+TAILS();B=B+TAILS();}
  V r=hsum(A)+pm(P.w.u)*hsum(B); return lo8(r); }
// mode B: D and derivatives
template<int N,bool DR> static void evB(V L,V y,bool tail,R&o){ nev++; V z(0.),H=z,Hl=z,Hy=z; V dl(0.); if(tail){V Y(y.l,y.l);dl=V(2.)/sq(Y);dl.l=dl.u;}
  auto side=[&](const Side&d,int ty,V g,V*T0,V*Tl,V*Ty){ V ps[N+1],p[N+1]; if(tail){for(int k=0;k<=N;k++)ps[k]=V(0.);if(ty>0)ps[0]=dl;} else psiy<N,DR?1:0>(d.Tt,g,y,ps,p,0); const V*ph=DR?d.phB:d.phC;
    if(ty>0){ V q[N+1],X[N+1]; for(int k=0;k<=N;k++)q[k]=d.psi1[k]-ps[k]; mul<N>(ph,q,X); for(int k=0;k<=N;k++)T0[k]=L*X[k]; if(DR){mul<N>(X,d.psi1,Tl);for(int k=0;k<=N;k++)Tl[k]=X[k]-L*Tl[k]; if(!tail){mul<N>(ph,p,Ty);for(int k=0;k<=N;k++)Ty[k]=-(L*Ty[k]);}} }
    else { V G[N+1]; expser<N>(L,ps,G); for(int k=0;k<=N;k++)T0[k]=G[k]-ph[k]; if(DR){ V X[N+1];mul<N>(d.psi1,ph,Tl);mul<N>(ps,G,X);for(int k=0;k<=N;k++)Tl[k]=Tl[k]-X[k]; if(!tail){mul<N>(G,p,Ty);for(int k=0;k<=N;k++)Ty[k]=-(L*Ty[k]);} } } };
  for(const Grp&g:G_){ if(g.ty>0&&hi8(g.r.phB[0])<1e-40){ V e=mulp(E1em(1e-40),1e7)*g.h; H=H+e;Hl=Hl+e;Hy=Hy+e; continue; } if(g.ty){ V a0[N+1],a1[N+1],a2[N+1],b0[N+1],b1[N+1],b2[N+1]; side(g.p,g.ty,g.g,a0,a1,a2);side(g.r,g.ty,g.g,b0,b1,b2);
      if(!DR)H=H+quad<N>(g.p.fC,a0,g.r.fC,b0,g.h); else {Hl=Hl+quad<N>(g.p.fB,a1,g.r.fB,b1,g.h)+quad<N>(g.p.fl,a0,g.r.fl,b0,g.h);if(!tail)Hy=Hy+quad<N>(g.p.fB,a2,g.r.fB,b2,g.h);} } // |f|<2,|psi_1-psi_y|<=80,|p|<=t^3/6<340, lam<=400: |f_l|.. all products < 2.5e6 per unit length (times 4h)
    else { V c0[N+1],c1[N+1],c2[N+1],e0[N+1],e1[N+1],e2[N+1]; side(g.r,1,g.g,c0,c1,c2);side(g.r,-1,g.g,e0,e1,e2); V w=mulp(g.h,4); if(!DR)H=H+w*g.m0C*hull(c0[0],e0[0]); else {Hl=Hl+w*(g.m0B*hull(c1[0],e1[0])+g.m0l*hull(c0[0],e0[0]));if(!tail)Hy=Hy+w*g.m0B*hull(c2[0],e2[0]);} } }
  if(F.gs){H=H+TAILS();Hl=Hl+TAILS();Hy=Hy+TAILS();}
  if(!DR)o.H=hsum(H); else {o.Hl=hsum(Hl);o.Hy=hsum(Hy);o.Ht=V(0.);} }
static double l1norm(V x){return hi8(mag(x));}
static double up(double x){return x*(1+1e-12);} // products below are outward by far more than their rounding
static long nbox=0,nl=0;static double minH=9,m1=9,m2=9;static double LA,LB_,lc;static const char*why="";
FI V mid1(double a,double b){return V(.5*(a+b));}
static int rec(double t0,double t1,double y0,double y1,bool tail,int dep){ nbox++; bool mb=F.kap>0; R c,b; V th(t0,t1),y(y0,y1);
  double yc=.5*(y0+y1),tc=.5*(t0+t1); if(mb){evB<NM,false>(P.Lc,tail?y:V(yc),tail,c);} else evA<NM,false>(P.Lc,V(tc),tail?y:V(yc),tail,c); double hc=lo8(c.H);
  if(hi8(c.H)<=0){printf("NEGATIVE at lam=%.17g th=%.17g y=%.17g: H<=%g\n",lc,tc,yc,hi8(c.H));return -1;}
  if(hc<=0){return 0;}
  if(mb)evB<ND,true>(P.L,y,tail,b); else evA<ND,true>(P.L,th,y,tail,b);
  double wl=lane(P.w.u,0),wt=up(std::max(t1-tc,tc-t0)),wy=up(std::max(y1-yc,yc-y0)); double el=up(wl*l1norm(b.Hl)),et=mb?0:up(wt*l1norm(b.Ht)),ey=tail?0:up(wy*l1norm(b.Hy)); double lo=hc-up(el+et+ey);
  if(lo>0){minH=std::min(minH,lo);return 1;} if(el>.6*hc&&el>.5*std::max(et,ey))return 0; if(dep>40)return 0; if(et==0&&ey==0)return 0;
  int r; if(et>=ey){r=rec(t0,tc,y0,y1,tail,dep+1);return r==1?rec(tc,t1,y0,y1,tail,dep+1):r;} r=rec(t0,t1,y0,yc,tail,dep+1);return r==1?rec(t0,t1,yc,y1,tail,dep+1):r; }
// for mode B, D_yy/lam = W1 (same formula: D=lam H at theta=0)
static bool w1(double y0,double y1,int dep){nbox++;double g=win<ND>(1,V(0.),V(y0,y1));if(g>0){m1=std::min(m1,g);return true;}if(dep>14)return false;double m=.5*(y0+y1);if(y1-y0<1e-6)return false;return w1(y0,m,dep+1)&&w1(m,y1,dep+1);}
static bool w2(double t0,double t1,double y0,double y1,int dep){nbox++;double g=win<ND>(2,V(t0,t1),V(y0,y1));if(g>0){m2=std::min(m2,g);return true;}if(dep>14)return false;double m;if(t1-t0>2*(y1-y0)){m=.5*(t0+t1);return w2(t0,m,y0,y1,dep+1)&&w2(m,t1,y0,y1,dep+1);}m=.5*(y0+y1);return w2(t0,t1,y0,m,dep+1)&&w2(t0,t1,m,y1,dep+1);}
static double PIECE=1./32,PB=.12; static double wfail1=0;
static bool lamrec(double a,double b,int dep,int verb){ LA=a;LB_=b;lc=.5*(a+b); lamset(a,b); bool mb=F.kap>0; build(mb?std::min(PIECE,PB/std::sqrt(b)):PIECE); if(!mb){Pcc=Pser(lc);dPcB=V(dPser(a).l,dPser(b).u);} // (1-p0)/lam is convex
  double yl,yr,T0=.06,Y=6; if(mb){yl=1-.35/std::sqrt(std::max(b,12.));yr=1+.35/std::sqrt(std::max(b,12.));Y=std::max(8.,2.6*std::sqrt(b));} else {yl=.87;yr=1.17;}
  bool ok=true;int r=1; if(!w1(yl,yr,0)){ok=false;why="Hyy";} if(ok&&!mb&&!w2(0,T0,yl,yr,0)){ok=false;why="Hth";}
  if(ok){ struct B{double t0,t1,y0,y1;bool tl;}; std::vector<B> q; if(mb)q={{0,0,Y,Y,true},{0,0,0,yl,false},{0,0,yr,2.6,false},{0,0,2.6,8,false},{0,0,8,Y,false}}; else q={{0,1,Y,Y,true},{T0,1,yl,yr,false},{0,1,F.x0,yl,false},{0,1,yr,Y,false}};
    int i=0;for(auto&x:q){i++;if(mb&&x.y1>8&&!x.tl)build(std::min(PIECE,.15/Y)); r=rec(x.t0,x.t1,x.y0,x.y1,x.tl,0);if(r!=1){ok=false;static char s[20];sprintf(s,"reg%d",i);why=s;break;}} }
  if(ok){nl++;if(verb)printf("ok [%.17g,%.17g] dep %d pieces %zu*8 boxes %ld ev %ld minH %.2e W1 %.2e W2 %.2e mix %.1e\n",a,b,dep,G_.size(),nbox,nev,minH,m1,m2,mixlen),fflush(stdout);return true;}
  if(verb>1)printf("split [%g,%g] %s\n",a,b,why); if(r==-1||dep>11){printf("FAIL [%.17g,%.17g] %s\n",a,b,why);return false;} double m=.5*(a+b);return lamrec(a,m,dep+1,verb)&&lamrec(m,b,dep+1,verb); }
#ifndef NOMAIN
int main(int c,char**v){ vinit();binit();aninit(); int k=atoi(v[1]);F=FAM[k];double w=c>2?atof(v[2]):.02;int verb=c>3?atoi(v[3]):0;double l0=c>4?atof(v[4]):F.l0,l1=c>5?atof(v[5]):F.l1; if(l0<F.l0||l1>F.l1)return 1; auto t=std::chrono::steady_clock::now();
  bool ok=true;double a=l0;int n=std::max(1,(int)ceil((F.kap>0?log(l1/l0):l1-l0)/w-1e-9));for(int i=0;i<n&&ok;i++){double b=i==n-1?l1:F.kap>0?l0*exp((i+1)*log(l1/l0)/n):l0+(l1-l0)*(i+1)/n;ok=lamrec(a,b,0,verb);a=b;}
  printf("family %d lam [%g,%g] x0 %g: %s; lam-boxes %ld boxes %ld evaluations %ld; least lower bounds: H %.2e, H_yy %.2e, H_theta %.2e; %.1f s\n",k,l0,l1,F.x0,ok&&a==l1?"PROVED":"NOT PROVED",nl,nbox,nev,minH,m1,m2,std::chrono::duration<double>(std::chrono::steady_clock::now()-t).count()); return !ok; }
#endif
