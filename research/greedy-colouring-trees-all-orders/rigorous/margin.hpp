// Rigorous lower bound of the left side of (2) for a rule K -> (K',p), for all (tau1,tau2) in [0,1]^2.
// The options (k,theta) in Corollary 6 are chosen by this program, separately on every cell of s.
#pragma once
#include "models.hpp"
#include <array>
static const int NKX=8; static const int KX[NKX]={1,2,3,4,5,7,8,14};
static int kpos(int k){ for(int i=0;i<NKX;i++) if(KX[i]==k) return i; abort(); }
static const int NTH=8; static const double TH[NTH]={1,0.7,0.5,0.35,0.2,0.1,0.05,0.02};
struct Opt{ int fn,k,kp; double th; // weights as functions of s in cell l: mean and range/4 of an upper bound of c(s)A(x,s)
  double Nm[NMAX],Nr[NMAX],Gm[NMAX],Gr[NMAX],Mm[NMAX],Mr[NMAX]; double w0; }; // N: x beyond the cell, G: x in the cell, M: x before the cell (times x^k); cell 0: int s^2 c max(theta,A)
static std::vector<Opt*> OPT[6]; // channels X+,X-,Y+,Y-,W+,W-
static double PM[NKX][NMAX],PS[NKX][NMAX],PR[NKX][NMAX];     // x^k = PM + PS*tau + rest in [0,PR]
static void buildWeights(const Tab&T,int Nq){ int n=MS.n;
  for(int q=0;q<NKX;q++) CELLS{ int k=KX[q]; Iv a(MS.E[i]),b(MS.E[i+1]),m=(a+b)/Iv(2.0),h(MS.h[i]);
      Iv pm=ipown(m,k),ps=Iv((double)k)*ipown(m,k-1)*h; double lo=pm.lo; PM[q][i]=pm.hi; PS[q][i]=ps.hi;
      Iv r=k>=2?Iv(k*(k-1)/2.0)*ipown(b,k-2)*h*h:Iv(0.0); PR[q][i]=(r+Iv(pm.hi-lo)+Iv(2*(ps.hi-ps.lo))).hi; }
  // breakpoints inside the cells: midpoint, table nodes, and geometric points near 1
  std::vector<std::vector<double>> bp(n); CELLS{ std::vector<double> v={MS.E[i],MS.E[i+1],(MS.E[i]+MS.E[i+1])/2}; for(double t:T.t) if(t>MS.E[i]&&t<MS.E[i+1]) v.push_back(t);
      if(i==n-1){ double d=MS.h[i]/2; while(1-d<T.t[0]){ v.push_back(1-d); d/=2; } } std::sort(v.begin(),v.end()); v.erase(std::unique(v.begin(),v.end()),v.end()); bp[i]=v; }
  std::map<std::pair<int,int>,std::vector<std::vector<double>>> AP; // (k,theta index) -> per cell, per piece: upper bound of A at the right end
  auto apsi=[&](int k,int ti)->std::vector<std::vector<double>>&{ return AP[{k,ti}]; };
  for(int q=0;q<NKX;q++) for(int j=0;j<NTH;j++) apsi(KX[q],j).resize(n);
  CELLS for(size_t p=0;p+1<bp[i].size();p++){ double s=bp[i][p+1]; 
      if(s<1){ Grid G=mk(s,Nq); for(int q=0;q<NKX;q++) for(int j=0;j<NTH;j++) apsi(KX[q],j)[i].push_back(Psi_up(KX[q],0,TH[j],G)); }
      else for(int q=0;q<NKX;q++) for(int j=0;j<NTH;j++) apsi(KX[q],j)[i].push_back(-1); } // last piece [t0,1]: separately
  auto add=[&](int ch,int fn,int k,int j){ Opt*o=new Opt; memset(o,0,sizeof *o); o->fn=fn;o->k=k;o->kp=kpos(k);o->th=TH[j]; auto&A=apsi(k,j);
    Iv g(T.gamma); double am=std::max(TH[j],A[0].back()); // cell 0: c(s)=C (t_end/s)^gamma
    o->w0=(Iv(T.C[T.n-1][fn])*ipow(Iv(T.t[T.n-1]),g)*ipow(Iv(MS.E[1]),Iv(3.0)-g)/(Iv(3.0)-g)*Iv(am)).hi;
    for(int i=1;i<n;i++){ Iv Ns(0.0),Gs(0.0),Ms(0.0); double Nl=1e300,Nh=0,Gl=1e300,Gh=0; Iv hh=Iv(2*MS.h[i]);
      for(size_t p=0;p+1<bp[i].size();p++){ double u=bp[i][p],v=bp[i][p+1]; Iv cu=T.val(fn,u),cv=v<1?T.val(fn,v):Iv(0.0),len=(Iv(v)-Iv(u))/hh,cm=(cu+cv)/Iv(2.0); // convex on pieces: trapezoid from above
        double a=A[i][p];
        if(a>=0){ Ns=Ns+cm*len*Iv(a); Nh=std::max(Nh,(cu*Iv(a)).hi); Nl=std::min(Nl,(cv*Iv(a)).lo); double b=std::max(a,TH[j]); Gs=Gs+cm*len*Iv(b); Gh=std::max(Gh,(cu*Iv(b)).hi); Gl=std::min(Gl,(cv*Iv(b)).lo); }
        else { // [t0,1]: c=kappa*eps, A<=(log(1/theta)+log((1-eps)/(eps L)))(1-eps)/(eps L), L=log(1/eps)>=L0>1  =>  c*A<=kappa*(1+log(1/theta)/L0); and c*theta<=kappa*eps0
          Iv e0=Iv(1.0)-Iv(u),ka=cu/e0,L0=-ilog(e0); double w=(ka*(Iv(1.0)-ilog(Iv(TH[j]))/L0)).hi; w=std::max(w,(ka*e0).hi); Ns=Ns+Iv(w)*len; Gs=Gs+Iv(w)*len; Nh=std::max(Nh,w); Gh=std::max(Gh,w); Nl=std::min(Nl,w); Gl=std::min(Gl,w); }
        Iv mu=cu*Iv(TH[j])/ipown(Iv(u),k),mv=cv*Iv(TH[j])/ipown(Iv(v),k); Ms=Ms+(mu+mv)/Iv(2.0)*len; }
      Iv rm=(T.val(fn,MS.E[i])/ipown(Iv(MS.E[i]),k)-(MS.E[i+1]<1?T.val(fn,MS.E[i+1])/ipown(Iv(MS.E[i+1]),k):Iv(0.0)))*Iv(TH[j]);
      o->Nm[i]=Ns.hi;o->Nr[i]=(Nh-Nl)/4;o->Gm[i]=Gs.hi;o->Gr[i]=(Gh-Gl)/4;o->Mm[i]=Ms.hi;o->Mr[i]=rm.hi/4; }
    OPT[ch].push_back(o); };
  for(int f=0;f<NF;f++){ int s=NAMES[f].s>0?0:1,k=NAMES[f].k; for(int j=0;j<NTH;j++){ if(NAMES[f].f=='d') add(0+s,f,k,j); if(NAMES[f].f=='c'){ add(2+s,f,k,j); if(j<6) add(4+s,f,k,j);} if(NAMES[f].f=='e') add(4+s,f,k,j); } } }
struct Eff{ double Nm[NMAX],Nr[NMAX],Gm[NMAX],Gr[NMAX],Mm[NKX][NMAX],Mr[NKX][NMAX],w0; };
static void effZero(Eff&e){ memset(&e,0,sizeof e); }
struct Strat{ Eff e[6]; };
static Strat DEFAULT;
// score: sum over test points; pick the best option on every cell
struct Score{ std::vector<std::array<double,NMAX>> s[6]; };
static void scoreZero(Score&S){ for(int c=0;c<6;c++){ S.s[c].resize(OPT[c].size()); for(auto&a:S.s[c]) a.fill(0); } }
static void scoreAdd(Score&S,int i,int j,double w,double fade){ // x in cell i, y in cell j
  int n=MS.n; for(int c=0;c<6;c++) for(size_t o=0;o<OPT[c].size();o++){ const Opt&q=*OPT[c][o]; auto&a=S.s[c][o]; int z=c<2?i:c<4?j:std::min(i,j); double xk=PM[q.kp][z]; int from=(c>=2&&c<4)?i:0;
      if(fade!=1) for(int l=0;l<n;l++) a[l]*=fade;
      for(int l=std::max(1,from);l<z;l++) a[l]+=w*(q.Nm[l]);
      if(z>=std::max(1,from)) a[z]+=w*q.Gm[z];
      for(int l=std::max(z+1,std::max(1,from));l<n;l++) a[l]+=w*xk*q.Mm[l];
      if(from==0) a[0]+=w*q.w0; } }
static void bestResponse(const Score&S,Strat&R,double a){ // R=(1-a)R+a*best
  int n=MS.n; double b=1-a; for(int c=0;c<6;c++){ Eff&e=R.e[c]; if(a==1) effZero(e); else { for(int l=0;l<n;l++){ e.Nm[l]*=b;e.Nr[l]*=b;e.Gm[l]*=b;e.Gr[l]*=b; } for(int k=0;k<NKX;k++) for(int l=0;l<n;l++){ e.Mm[k][l]*=b; e.Mr[k][l]*=b; } e.w0*=b; }
    for(int l=0;l<n;l++){ size_t bo=0; double bv=1e300; for(size_t o=0;o<OPT[c].size();o++) if(S.s[c][o][l]<bv){ bv=S.s[c][o][l]; bo=o; } const Opt&q=*OPT[c][bo];
      if(l==0){ e.w0+=a*q.w0; continue; } e.Nm[l]+=a*q.Nm[l];e.Nr[l]+=a*q.Nr[l];e.Gm[l]+=a*q.Gm[l];e.Gr[l]+=a*q.Gr[l];e.Mm[q.kp][l]+=a*q.Mm[l];e.Mr[q.kp][l]+=a*q.Mr[l]; } } }
// convex combinations are rounded: all effective weights are multiplied by 1+1e-10 in the evaluation (sum of factors b,a is 1 up to 1e-13)
struct Rule{ bool absD=false; Iv cst; Fn FH,G,F,GH; double Dm[6][NMAX],Dr[6][NMAX],K[6]; }; // cst + ... ; D split in positive/negative parts: mean and range, K=sup|D|/s^2 on [0,s1]
static void split(const Fn&D,Iv dd,double*mp,double*rp,double&Kp,double*mn,double*rn,double&Kn){ int n=MS.n; Kp=std::max(0.0,up(dd.hi/2)); Kn=std::max(0.0,up(-dd.lo/2));
  CELLS{ double lo=flo(D,i),hi=fhi(D,i),av=D.c[0][i]+D.c[2][i]/3+D.c[4][i]/5,er=(std::fabs(D.c[0][i])+std::fabs(D.c[2][i])+std::fabs(D.c[4][i]))*8*U+D.e[i]*(1+1e-13);
    double p=lo>=0?std::min(hi,av+er):std::max(hi,0.0),q=hi<=0?std::min(-lo,er-av):std::max(-lo,0.0); double pr=lo>=0?hi-lo:p,qr=hi<=0?hi-lo:q;
    if(i<MS.nsmall){ double s2=MS.E[i+1]*MS.E[i+1]; p=std::min(p,Kp*s2);q=std::min(q,Kn*s2);pr=std::min(pr,Kp*s2);qr=std::min(qr,Kn*s2); }
    mp[i]=std::max(p,0.0);rp[i]=pr;mn[i]=std::max(q,0.0);rn[i]=qr; } }
// D= sum over K minus weighted sum over K' (constants 1 cancel). The multisets K,K' satisfy |K|=sum p|K'| exactly (checked by the caller).
static void makeRule(Rule&R,const Prod&D){ static Fn t,g,f,h; Iv z; R.cst=D.sf; t=D.X;axpy(t,-1,D.PX);integ(t,f); t=D.Y;axpy(t,-1,D.PY);integ(t,g); t=D.Z;axpy(t,-1,D.PZ);integ(t,h);
  R.F=f;R.G=g;R.FH=f;axpy(R.FH,-1,h);R.GH=g;axpy(R.GH,-1,h);
  split(D.X,D.jx.dd,R.Dm[0],R.Dr[0],R.K[0],R.Dm[1],R.Dr[1],R.K[1]); split(D.Y,D.jy.dd,R.Dm[2],R.Dr[2],R.K[2],R.Dm[3],R.Dr[3],R.K[3]);
  t=D.Y;axpy(t,-1,D.Z); split(t,D.jy.dd-D.jz.dd,R.Dm[4],R.Dr[4],R.K[4],R.Dm[5],R.Dr[5],R.K[5]); }
struct Chan{ double N[NMAX],G[NMAX],M[NKX][NMAX+1]; bool use[NKX]; }; // penalties per cell; M: suffix sums over cells > ... : M[k][i]=sum_{l>=i}
// absD: only a bound of |D| is known (stored in both signs); then the larger of the two weights is taken cell by cell.
// Where D has one sign on the whole cell (D_X>=0, D_W<=0 when an arm is deleted), the larger of the two cell means is enough. D_Y can change its sign inside a cell, so there
// the mean of the pointwise maximum is needed: maxMean bounds it. n: upper bound of the mean, r: range/4 on the cell, so the weight lies in [n-4r,n+4r].
static double maxMean(double n1,double r1,double n2,double r2){ double a1=n1-4*r1,b1=n1+4*r1,a2=n2-4*r2,b2=n2+4*r2; if(a1>=b2*(1+1e-9)) return n1; if(a2>=b1*(1+1e-9)) return n2;
  double u=std::max(b1,b2),v=n1+std::max(0.0,b2-a1),w=n2+std::max(0.0,b1-a2); return std::min(u,std::min(v,w))*(1+1e-9); }
static void chan(Chan&C,const Rule&R,const Strat&S,int c0){ int n=MS.n; memset(&C,0,sizeof C);
  if(R.absD){ const Eff&e=S.e[c0],&g=S.e[c0+1]; const double*m=R.Dm[c0],*r=R.Dr[c0]; auto mx=[](double a,double b){ return a>b?a:b; }; auto mm=[&](double n1,double r1,double n2,double r2){ return c0==2?maxMean(n1,r1,n2,r2):mx(n1,n2); };
    for(int l=1;l<n;l++){ double w=2*MS.h[l]; C.N[l]=w*(m[l]*mm(e.Nm[l],e.Nr[l],g.Nm[l],g.Nr[l])+r[l]*mx(e.Nr[l],g.Nr[l])); C.G[l]=w*(m[l]*mm(e.Gm[l],e.Gr[l],g.Gm[l],g.Gr[l])+r[l]*mx(e.Gr[l],g.Gr[l])); }
    C.N[0]=C.G[0]=R.K[c0]*mx(e.w0,g.w0); for(int k=0;k<NKX;k++) for(int l=1;l<n;l++) C.M[k][l]=2*MS.h[l]*(m[l]*mm(e.Mm[k][l],e.Mr[k][l],g.Mm[k][l],g.Mr[k][l])+r[l]*mx(e.Mr[k][l],g.Mr[k][l])); }
  else for(int c=c0;c<c0+2;c++){ const Eff&e=S.e[c]; const double*m=R.Dm[c],*r=R.Dr[c];
    for(int l=1;l<n;l++){ double w=2*MS.h[l]; C.N[l]+=w*(m[l]*e.Nm[l]+r[l]*e.Nr[l]); C.G[l]+=w*(m[l]*e.Gm[l]+r[l]*e.Gr[l]); }
    C.N[0]+=R.K[c]*e.w0; C.G[0]+=R.K[c]*e.w0;
    for(int k=0;k<NKX;k++) for(int l=1;l<n;l++) C.M[k][l]+=2*MS.h[l]*(m[l]*e.Mm[k][l]+r[l]*e.Mr[k][l]); }
  for(int k=0;k<NKX;k++){ for(int l=n-1;l>=0;l--) C.M[k][l]+=C.M[k][l+1]; C.use[k]=C.M[k][0]>0; } }
static const double RND=1+1e-9;  // covers rounding in sums of nonnegative penalty terms
// lower bound over cell i of  f(x) - sum_k x^k S_k , S_k given per cell
struct Side{ double b0[NMAX],b1[NMAX],b2[NMAX]; };
static void sideInit(Side&s,const Fn&f){ int n=MS.n; CELLS{ s.b0[i]=f.c[0][i]; s.b1[i]=f.c[1][i]; s.b2[i]=(std::max(0.0,-f.c[2][i])+std::fabs(f.c[3][i])+std::max(0.0,-f.c[4][i])+std::fabs(f.c[5][i])+f.e[i])*(1+1e-12); } }
static void sideM(Side&s,const Chan&C,int shift){ int n=MS.n; for(int k=0;k<NKX;k++) if(C.use[k]) CELLS{ double S=C.M[k][i+shift]*RND; s.b0[i]-=S*PM[k][i]; s.b1[i]-=S*PS[k][i]; s.b2[i]+=S*PR[k][i]*RND; } }
static double evalStrat(const Rule&R,const Strat&S,int&wi,int&wj){ int n=MS.n; static Chan X,Y,W; chan(X,R,S,0);chan(Y,R,S,2);chan(W,R,S,4);
  static double pX[NMAX],pW[NMAX],pY[NMAX]; double a=0,b=0,c=0; CELLS{ pX[i]=(a+X.G[i])*RND; pW[i]=(c+W.G[i])*RND; pY[i]=b; a+=X.N[i]; b+=Y.N[i]; c+=W.N[i]; }
  static Side s; static double A[NMAX],B[NMAX]; double best=1e300;
  auto low=[&](const Side&q,int i){ return q.b0[i]-std::fabs(q.b1[i])-q.b2[i]; };
  sideInit(s,R.FH); sideM(s,X,1); sideM(s,W,1); CELLS A[i]=low(s,i)-pX[i]-pW[i];
  sideInit(s,R.G); sideM(s,Y,1); CELLS B[i]=low(s,i)-Y.G[i]*RND;
  { double m=1e300; int mi=0; CELLS{ double v=A[i]+pY[i]*(1-1e-9); if(v<m){ m=v; mi=i; } double q=m+B[i]-pY[i]*RND; if(q<best){ best=q; wi=mi; wj=i; } } }
  // y<=x
  static Side u; sideInit(s,R.F); sideM(s,X,1); CELLS A[i]=low(s,i)-pX[i];
  { double v; sideInit(u,R.GH); sideM(u,W,1); for(int i=0;i<n;i++) u.b0[i]-=pW[i];
    static double b0[NMAX],b1[NMAX],b2[NMAX];
    for(int i=0;i<n;i++){ // x in cell i, y in cells j<i ; s runs over cells l>=i, y^k terms with M[k][i]
      for(int j=0;j<i;j++){ b0[j]=u.b0[j];b1[j]=u.b1[j];b2[j]=u.b2[j]; }
      for(int k=0;k<NKX;k++) if(Y.use[k]){ double Q=Y.M[k][i]*RND; const double*pm=PM[k],*ps=PS[k],*pr=PR[k]; for(int j=0;j<i;j++){ b0[j]-=Q*pm[j]; b1[j]-=Q*ps[j]; b2[j]+=Q*pr[j]*RND; } }
      double m=1e300; for(int j=0;j<i;j++) m=std::min(m,b0[j]-std::fabs(b1[j])-b2[j]);
      if(A[i]+m<best){ best=A[i]+m; wi=i; for(int j=0;j<i;j++) if(b0[j]-std::fabs(b1[j])-b2[j]==m) wj=j; }
      // same cell
      double c0=u.b0[i],c1=u.b1[i],c2=u.b2[i]; for(int k=0;k<NKX;k++) if(Y.use[k]){ double Q=Y.M[k][i+1]*RND; c0-=Q*PM[k][i];c1-=Q*PS[k][i];c2+=Q*PR[k][i]*RND; }
      v=A[i]+c0-std::fabs(c1)-c2-Y.G[i]*RND; if(v<best){ best=v; wi=wj=i; } } }
  double cs=R.cst.lo; if(!(std::fabs(cs)<100)||!(best<1e6)) return -1e9; 
  return cs+best-1e-9; } // 1e-9: rounding of the signed sums (all terms below 1e4 in absolute value where the result is positive)
static long EVALS=0;
static double margin(const Rule&R,double target,int maxit,int*pi=0,int*pj=0){ int wi=0,wj=0; double m=evalStrat(R,DEFAULT,wi,wj); EVALS++; double best=m; if(pi){*pi=wi;*pj=wj;} if(m>=target||maxit==0) return best;
  static Score S; static Strat A; scoreZero(S); 
  A=DEFAULT; for(int it=1;it<=maxit;it++){ scoreAdd(S,wi,wj,1,it<8?1:0.97); 
    double a=it==1?1.0:2.0/(it+1.5); if(a<0.03) a=0.03; bestResponse(S,A,a); m=evalStrat(R,A,wi,wj); EVALS++; if(m>best){ best=m; if(pi){*pi=wi;*pj=wj;} } if(m>=target) return m; }
  return best; }
static void setDefault(){ Score S; scoreZero(S); int n=MS.n; for(double x:{0.02,0.05,0.1,0.2,0.3,0.45,0.6,0.8,1.0}) for(double y:{0.02,0.1,0.3,0.5,1.0}){ int i=0,j=0; while(i<n-1&&MS.E[i+1]<x) i++; while(j<n-1&&MS.E[j+1]<y) j++; scoreAdd(S,i,j,1,1); } bestResponse(S,DEFAULT,1); }
