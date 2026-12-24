// second program: Taylor quadrature with Lagrange remainder. s = c + h*sigma, sigma in [-1,1].
// A function g is held as coefficients g_0..g_N at the centre ("p") and as enclosures of g_k over the whole piece ("r").
// int g ds over the piece = 2h * [ sum_{k even <N} g_k(centre)/(k+1) + g_N(whole piece)/(N+1) ], N even.
#pragma once
#include "vi.h"
static const int NM=8; // stored order
template<int N> struct T{V c[N+1];};
template<int N> FI void mul(const V*a,const V*b,V*r){for(int k=0;k<=N;k++){V s=a[0]*b[k];for(int j=1;j<=k;j++)s=s+a[j]*b[k-j];r[k]=s;}}
struct Fam{double l0,l1,x0;int m1;double a1,b1;int m2;double a2,b2;double kap;int gs=0;};
static const Fam FAM[]={{0,.1,.35,1,.002,-1.398,4,-.14,2.915,0},{.1,.2,.4,1,.171,-1.767,4,-.446,3.559,0},{.2,.3,.45,1,.129,-1.156,4,-.361,2.408,0},{.3,.5,.5,1,.12,-.824,4,-.331,1.765,0},{.5,.8,.5,1,-.046,-.495,4,.01,1.088,0},{.8,1.2,.5,1,0,-.566,4,.026,1.089,0},{1.2,2,.5,1,-.679,-.005,4,1.181,.134,0},{2,3,.5,1,.077,-.22,4,.25,.268,0},{3,40,0,0,0,0,5,0,0,1.1},{40,400,0,0,0,0,12,0,0,1},{3,400,0,0,0,0,0,0,0,1,1}}; // last: Gaussian kernel exp(-b u^2), b=6 sqrt(lam), K=1/lam
static Fam F;
// ---- A(lam)=2 lam (I0/I1-1) = 4-2 lam(1-rho2), rho_v=I_v/I_{v-1}=1/(2v/lam+rho_{v+1}) in [0,1]
static V rho2(V L){ int v0=(int)hi8(L)+60; V r(0.,1.); for(int v=v0;v>=2;v--) r=L/(V(2.*v)+L*r); return r;}
static V Apt(double l){V L(l);return V(4.)-mulp(L*(V(1.)-rho2(L)),2);}
struct LP{V bc,bb,db;V L,Lc,w,A,Ac,dA,K1,K2,K1c,K2c,d1,d2;}; static LP P;
static V one(){return V(1.);}
static void lamset(double a,double b){ double lc=.5*(a+b); P.L=V(a,b);P.Lc=V(lc); D8 wd=radp(P.L,S1d(lc)); P.w=V(wd,wd); P.Ac=Apt(lc);
  P.A=V(Apt(b).l,Apt(a).u); // A decreases (Lemma 2 of the paper)
  if(b<=1.05){V r=rho2(P.L); P.dA=mulp(P.L-one(),2)-mulp(r,4)-mulp(P.L*sq(r),2);} else P.dA=mulp(one()-P.A,2)+P.A*(V(4.)-P.A)/mulp(P.L,2);
  P.A=meet(P.A,P.Ac+pm(P.w.u)*P.dA);
  if(F.gs){ // k1 = N(s;b_c), k2 = d/dlam [ N(s;b(lam))/lam ] over the box
    P.K1=P.K1c=one()/P.Lc;P.K2=P.K2c=P.d1=V(0.);P.d2=one(); auto sr=[](V x){return V(_mm512_sqrt_round_pd(x.l,RDN),_mm512_sqrt_round_pd(x.u,RUP));}; P.bc=mulp(sr(P.Lc),6);P.bb=mulp(sr(P.L),6);P.db=V(3.)/sr(P.L); }
  else if(F.kap>0){V k(F.kap);P.K2=k/P.L;P.K2c=k/P.Lc;P.K1=P.K1c=P.d1=V(0.);P.d2=-(k/sq(P.L));}
  else {P.d1=V(F.b1);P.d2=V(F.b2);P.K1=V(F.a1)+P.d1*P.L;P.K2=V(F.a2)+P.d2*P.L;P.K1c=V(F.a1)+P.d1*P.Lc;P.K2c=V(F.a2)+P.d2*P.Lc;} }
// ---- basic Taylor coefficients in sigma for s in S (point or whole piece), exact half length h
static double BIN[13][13]; // C(2m,m+j)/4^m exact in double (24 choose 12 < 2^22)
static void binit(){for(int m=1;m<=12;m++){double c[25]={1};for(int n=1;n<=2*m;n++)for(int j=n;j>=1;j--)c[j]+=c[j-1];for(int j=0;j<=m;j++)BIN[m][j]=c[m+j]*std::ldexp(1.,-2*m);}}
struct Bas{V os[NM+1],sn[NM+1],k1[NM+1],k2[NM+1];}; // 1-s, sin(2 pi s)/(2 pi), kernels (halves and quarters included); zero for s>1 where needed
static void trig(V S,V om,V h,V*C){ // coefficients of cos(om s)
  V s,c; sincosV(om*S,s,c); V g=om*h,gp(1.); V d[4]={c,-s,-c,s}; for(int k=0;k<=NM;k++){C[k]=d[k&3]*gp*INVFACT[k];gp=gp*g;} }
static void kern(int m,V S,V h,bool left,V*out){ for(int k=0;k<=NM;k++)out[k]=V(0.); if(m==0)return; V C[NM+1]; // left: cos^2m/2 - sin^2m/4, right: -sin^2m/4 (argument pi s/2)
  for(int j=0;j<=m;j++){ double b=BIN[m][j]*(j?2:1); double wt=left?b*.5:0, ws=(j&1?-1:1)*b*.25; V q(wt-ws); if(j==0){out[0]=out[0]+q;continue;} trig(S,mulp(PI_,j),h,C); for(int k=0;k<=NM;k++)out[k]=out[k]+q*C[k]; } }
// (wt-ws is a dyadic number with few bits: exact)
// exp(-b (S+q)^2) in sigma, and its b-derivative -(S+q)^2 exp(..)
static void gker(V b,V S,double q,V h,V*G,V*Gb){ V U=S+V(q); V p[NM+1],u[NM+1]; for(int k=0;k<=NM;k++)p[k]=V(0.); p[0]=sq(U);p[1]=mulp(U*h,2);p[2]=sq(h); G[0]=Exp(-(b*p[0]));
  for(int k=1;k<=NM;k++){V s=p[1]*G[k-1];if(k>1)s=s+mulp(p[2],2)*G[k-2];G[k]=-(b*s*inv(V((double)k)));} mul<NM>(p,G,u);for(int k=0;k<=NM;k++)Gb[k]=-u[k]; }
static void gbasis(V S,V h,V*k1,V*k2){ V z(0.),a[NM+1],ab[NM+1],il=inv(P.L); V N[NM+1],Nb[NM+1]; for(int k=0;k<=NM;k++)k1[k]=N[k]=Nb[k]=z;
  const double q[3]={0,-1,1}; for(int i=0;i<3;i++){ double w=i?.25:.5; gker(P.bc,S,q[i],h,a,ab); for(int k=0;k<=NM;k++){V t=mulp(a[k],w);k1[k]=i?k1[k]-t:k1[k]+t;} gker(P.bb,S,q[i],h,a,ab); for(int k=0;k<=NM;k++){V t=mulp(a[k],w),tb=mulp(ab[k],w);N[k]=i?N[k]-t:N[k]+t;Nb[k]=i?Nb[k]-tb:Nb[k]+tb;} }
  for(int k=0;k<=NM;k++)k2[k]=il*(P.db*Nb[k]-il*N[k]); }
static void basis(V S,V h,__mmask8 left,Bas&B){ V z(0.); V kl[NM+1],kr[NM+1]; V s,c; sincosV(TWOPI*S,s,c); V g=TWOPI*h,gp=inv(TWOPI); V d[4]={s,c,-s,-c}; for(int k=0;k<=NM;k++){B.sn[k]=blend(left,z,d[k&3]*gp*INVFACT[k]);gp=gp*g;B.os[k]=z;}
  B.os[0]=blend(left,z,one()-S);B.os[1]=blend(left,z,-h); if(F.gs){gbasis(S,h,B.k1,B.k2);return;}
  kern(F.m1,S,h,true,kl);kern(F.m1,S,h,false,kr);for(int k=0;k<=NM;k++)B.k1[k]=blend(left,kr[k],kl[k]);
  kern(F.m2,S,h,true,kl);kern(F.m2,S,h,false,kr);for(int k=0;k<=NM;k++)B.k2[k]=blend(left,kr[k],kl[k]); }
struct Side{V Tt; V fC[NM+1],fB[NM+1],fl[NM+1],psi1[NM+1],t22[NM+1],kap[NM+1],phC[NM+1],phB[NM+1];};
struct Grp{int ty; V h,g; Side p,r; V S; V m0C,m0B,m0l;}; // ty +1, -1, 0(mixed); m0*: range of f over a mixed piece
static std::vector<Grp> G_; static double mixlen;
// psi_y(t)=(1-cos ty)/y^2 and its first two y-derivatives as series in sigma, t=T+g sigma
template<int N,int DER> FI void psiy(V Tt,V g,V y,V*ps,V*p,V*pp){ V z=Tt*y; CS q=csV(z); V s,c; sincosV(z,s,c); V a=y*g,g2=sq(g),T2=sq(Tt);
  ps[0]=T2*q.c0; ps[1]=Tt*q.s0*g; V aj(1.); V dc[4]={c,-s,-c,s},ds[4]={s,c,-s,-c}; V cj[N+1],sj[N+1]; for(int j=0;j+2<=N;j++){cj[j]=dc[j&3]*aj*INVFACT[j];sj[j]=ds[j&3]*aj*INVFACT[j];aj=aj*a;}
  static V R[NM+1]; static bool in=false; if(!in){in=true;for(int k=2;k<=NM;k++)R[k]=inv(V(k*(k-1.)));}
  for(int k=2;k<=N;k++)ps[k]=g2*cj[k-2]*R[k];
  if(DER>=1){ p[0]=T2*Tt*q.c1;p[1]=T2*q.s1*g; for(int k=2;k<=N;k++){int j=k-2;V u=Tt*sj[j];if(j>=1)u=u+g*sj[j-1];p[k]=-(g2*u*R[k]);} }
  if(DER>=2){ pp[0]=sq(T2)*q.c2;pp[1]=T2*Tt*q.s2*g; for(int k=2;k<=N;k++){int j=k-2;V u=T2*cj[j];if(j>=1)u=u+mulp(Tt*g,2)*cj[j-1];if(j>=2)u=u+g2*cj[j-2];pp[k]=-(g2*u*R[k]);} } }
// G=exp(-lam u), Q=(1-G)/lam (no division by lam)
template<int N> FI void expser(V L,const V*u,V*G){ G[0]=Exp(-(L*u[0])); static V I[NM+1]; static bool in=false; if(!in){in=true;for(int k=1;k<=NM;k++)I[k]=inv(V((double)k));}
  V ju[N+1]; for(int j=1;j<=N;j++)ju[j]=mulp(u[j],j); for(int k=1;k<=N;k++){V s=ju[1]*G[k-1];for(int j=2;j<=k;j++)s=s+ju[j]*G[k-j]; G[k]=-(L*s*I[k]);} }
template<int N> FI void Qser(V L,const V*u,V*G,V*Q){ G[0]=Exp(-(L*u[0])); Q[0]=u[0]*E0V(L*u[0]); static V I[NM+1]; static bool in=false; if(!in){in=true;for(int k=1;k<=NM;k++)I[k]=inv(V((double)k));}
  V ju[N+1]; for(int j=1;j<=N;j++)ju[j]=mulp(u[j],j); for(int k=1;k<=N;k++){V s=ju[1]*G[k-1];for(int j=2;j<=k;j++)s=s+ju[j]*G[k-j]; Q[k]=s*I[k];G[k]=-(L*Q[k]);} }
template<int N> FI void Qlser(V L,const V*u,const V*uG,V*Ql){ Ql[0]=sq(u[0])*E1V(L*u[0]); static V I[NM+1]; static bool in=false; if(!in){in=true;for(int k=1;k<=NM;k++)I[k]=inv(V((double)k));}
  for(int k=1;k<=N;k++){V s=u[1]*uG[k-1];for(int j=2;j<=k;j++)s=s+mulp(u[j],j)*uG[k-j]; Ql[k]=-(s*I[k]);} }
// 2 * int f P ds : even coefficients of the product
template<int N> FI V quad(const V*fp,const V*Pp,const V*fr,const V*Pr,V h){ static V O[NM+1]; static bool in=false; if(!in){in=true;for(int k=0;k<=NM;k++)O[k]=inv(V(k+1.));}
  V s(0.); for(int k=0;k<=N;k+=2){const V*a=k<N?fp:fr,*b=k<N?Pp:Pr;V t=a[0]*b[k];for(int j=1;j<=k;j++)t=t+a[j]*b[k-j]; s=s+t*O[k];} return mulp(s*h,4);}
// ---- partition of [0,2] by the sign of f on the whole lam box
FI V comb(const Bas&B,int k,V A,V K1,V K2){return B.os[k]+A*B.sn[k]+K1*B.k1[k]+K2*B.k2[k];}
static void sidef(const Bas&B,Side&d){ V W=pm(P.w.u); for(int k=0;k<=NM;k++){ d.fC[k]=comb(B,k,P.Ac,P.K1c,P.K2c); d.fl[k]=P.dA*B.sn[k]+P.d1*B.k1[k]+P.d2*B.k2[k]; d.fB[k]=d.fC[k]+W*d.fl[k]; } }
static V rng2(const V*p,const V*r){return p[0]+pm(mag(p[1]).u)+pm(mag(r[2]).u);} // g over the piece from order 2
struct Pc{double a,b;int g;}; static double SEND=2; // end of the s-range; beyond it (Gaussian kernel only) see TAILS
static void partition(double Lmax,std::vector<Pc>&out){ const double MINW=1./8192; std::vector<Pc> q,done; for(int i=0;i<(int)(32*SEND);i++)q.push_back({i/32.,(i+1)/32.,0});
  while(!q.empty()){ std::vector<Pc> nx; for(size_t i=0;i<q.size();i+=8){ alignas(64) double c[8],h[8],a[8],b[8]; __mmask8 lf=0; for(int j=0;j<8;j++){Pc e=i+j<q.size()?q[i+j]:q[i]; a[j]=e.a;b[j]=e.b;c[j]=.5*(e.a+e.b);h[j]=.5*(e.b-e.a); if(e.b<=1)lf|=1<<j;}
      V C(_mm512_load_pd(c),_mm512_load_pd(c)),H(_mm512_load_pd(h),_mm512_load_pd(h)),S(_mm512_load_pd(a),_mm512_load_pd(b)); Bas bp,br; basis(C,H,lf,bp);basis(S,H,lf,br); Side p,r; sidef(bp,p);sidef(br,r); V f=rng2(p.fB,r.fB);
      // right half: f = -(1/4) ss (K1 + K2 ss^3) (m=1,4) or -(K/4) ss^m ; ss=sin^2(pi s/2) decreases on [1,2]
      V sa,ca,sb,cb; sincosV(HPI*V(_mm512_load_pd(a),_mm512_load_pd(a)),sa,ca);sincosV(HPI*V(_mm512_load_pd(b),_mm512_load_pd(b)),sb,cb); V ss=meet(hull(sq(sa),sq(sb)),V(0.,1.)); V k=F.kap>0?P.K2:P.K1+P.K2*ss*sq(ss);
      for(int j=0;j<8&&i+j<q.size();j++){ Pc e=q[i+j]; int g=0; if(e.b<=1){ if(lane(f.l,j)>=0)g=1; else if(lane(f.u,j)<=0)g=-1; } else if(F.gs)g=-1; /* hand lemma: 2 kappa(s) < kappa(s-1) for s>=1 */ else { if(lane(k.l,j)>=0)g=-1; else if(lane(k.u,j)<=0)g=1; }
        if(g||e.b-e.a<=MINW){e.g=g;done.push_back(e);} else {double m=.5*(e.a+e.b);nx.push_back({e.a,m,0});nx.push_back({m,e.b,0});} } }
    q.swap(nx); }
  std::sort(done.begin(),done.end(),[](const Pc&x,const Pc&y){return x.a<y.a;}); double at=0; out.clear();
  for(auto&e:done){ if(e.a!=at){fprintf(stderr,"partition hole\n");abort();} at=e.b; if(!out.empty()&&out.back().g==e.g&&e.g!=0&&e.a!=1.0&&e.b-out.back().a<=Lmax)out.back().b=e.b; else out.push_back(e); } if(at!=SEND){fprintf(stderr,"partition end\n");abort();} }
static void build(double Lmax){ SEND=F.gs?(lo8(P.bb)<40?4:3):2; std::vector<Pc> pc; partition(Lmax,pc); G_.clear(); mixlen=0; for(int g:{1,-1,0}){ std::vector<Pc> v; for(auto&e:pc)if(e.g==g){v.push_back(e);if(!g)mixlen+=e.b-e.a;}
    // long pieces are split in halves until they are at most Lmax
    for(size_t i=0;i<v.size();i++)while(v[i].b-v[i].a>Lmax){double m=.5*(v[i].a+v[i].b);Pc n=v[i];n.a=m;v[i].b=m;v.push_back(n);}
    for(size_t i=0;i<v.size();i+=8){ Grp G; G.ty=g; alignas(64) double c[8],h[8],a[8],b[8]; __mmask8 lf=0; for(int j=0;j<8;j++){ if(i+j<v.size()){Pc e=v[i+j];a[j]=e.a;b[j]=e.b;} else {a[j]=b[j]=v[i].a;} c[j]=.5*(a[j]+b[j]);h[j]=.5*(b[j]-a[j]); if(c[j]<1||(b[j]<=1))lf|=1<<j; }
      V C(_mm512_load_pd(c),_mm512_load_pd(c)); G.h=V(_mm512_load_pd(h),_mm512_load_pd(h)); G.S=V(_mm512_load_pd(a),_mm512_load_pd(b)); G.g=TWOPI*G.h;
      for(int w=0;w<2;w++){ V S=w?G.S:C; Side&d=w?G.r:G.p; Bas B; basis(S,G.h,lf,B); sidef(B,d); d.Tt=TWOPI*S; psiy<NM,0>(d.Tt,G.g,V(1.),d.psi1,0,0); if(F.x0>0)psiy<NM,0>(d.Tt,G.g,V(F.x0),d.kap,0,0); else for(int k=0;k<=NM;k++)d.kap[k]=V(0.);
        for(int k=0;k<=NM;k++)d.t22[k]=V(0.); d.t22[0]=mulp(sq(d.Tt),.5);d.t22[1]=d.Tt*G.g;d.t22[2]=mulp(sq(G.g),.5); expser<NM>(P.Lc,d.psi1,d.phC);expser<NM>(P.L,d.psi1,d.phB); }
      G.m0C=rng2(G.p.fC,G.r.fC);G.m0B=rng2(G.p.fB,G.r.fB);G.m0l=rng2(G.p.fl,G.r.fl); G_.push_back(G);} } }
