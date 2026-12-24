// Functions on [0,1] as polynomials of degree 5 on cells with a rigorous error bound (Taylor models).
// On a cell with midpoint m and half length h: f(m+h*tau)=sum c_k tau^k + r, |r|<=e, |tau|<=1.
// Rounding: every sum of at most 6 products has error <= 7u*sum|.|; we add 16u. All error terms are multiplied by 1+1e-14.
#pragma once
#include "influence.hpp"
#include <cstring>
#include <algorithm>
static const int DEG=5; static const double U=0x1p-53, INF1=1+1e-14, TINY=1e-290;
static const int NMAX=384;
struct Mesh{ int n=0; double E[NMAX+1],h[NMAX]; int nsmall=0; double s1=0;
  double sr=1.5; // ratio of the cells below 2^-10
  void build(double ratio,double step){ E[0]=0; n=0; E[++n]=0x1p-30; while(E[n]<0x1p-10){ double y=std::nearbyint(E[n]*sr*0x1p50)*0x1p-50; E[++n]=y>0.98*0x1p-10?0x1p-10:y; }
    auto rnd=[](double x){ return std::nearbyint(x*0x1p36)*0x1p-36; };
    double x=E[n]; while(x*(ratio-1)<step){ x=rnd(x*ratio); E[++n]=x; } int m=(int)std::ceil((1-x)/step); double x0=x; for(int i=1;i<=m;i++) E[++n]=i==m?1.0:rnd(x0+(1-x0)*i/m);
    if(n>NMAX) abort(); for(int i=0;i<n;i++) h[i]=(E[i+1]-E[i])/2;         // exact: nodes below 2^-10 are multiples of 2^-50, the others of 2^-36
    for(int i=0;i<=n;i++) if(E[i]<=0x1p-13){ nsmall=i; s1=E[i]; } } };       // cells 0..nsmall-1 lie in [0,s1]
static Mesh MS;
struct alignas(64) Fn{ double c[DEG+1][NMAX]; double e[NMAX]; };
#define CELLS for(int i=0;i<n;i++)
static void setc(Fn&r,double v){ int n=MS.n; memset(&r,0,sizeof r); CELLS r.c[0][i]=v; }
static void mul(Fn&__restrict r,const Fn&__restrict a,const Fn&__restrict b){ int n=MS.n;
  CELLS{ double a0=a.c[0][i],a1=a.c[1][i],a2=a.c[2][i],a3=a.c[3][i],a4=a.c[4][i],a5=a.c[5][i];
    double b0=b.c[0][i],b1=b.c[1][i],b2=b.c[2][i],b3=b.c[3][i],b4=b.c[4][i],b5=b.c[5][i];
    r.c[0][i]=a0*b0; r.c[1][i]=a0*b1+a1*b0; r.c[2][i]=a0*b2+a1*b1+a2*b0; r.c[3][i]=a0*b3+a1*b2+a2*b1+a3*b0;
    r.c[4][i]=a0*b4+a1*b3+a2*b2+a3*b1+a4*b0; r.c[5][i]=a0*b5+a1*b4+a2*b3+a3*b2+a4*b1+a5*b0;
    a0=std::fabs(a0);a1=std::fabs(a1);a2=std::fabs(a2);a3=std::fabs(a3);a4=std::fabs(a4);a5=std::fabs(a5);
    b5=std::fabs(b5); b4=b5+std::fabs(b4); b3=b4+std::fabs(b3); b2=b3+std::fabs(b2); b1=b2+std::fabs(b1); b0=b1+std::fabs(b0); // suffix sums
    double tail=a1*b5+a2*b4+a3*b3+a4*b2+a5*b1, A=a0+a1+a2+a3+a4+a5, ea=a.e[i],eb=b.e[i];
    r.e[i]=(tail+A*eb+b0*ea+ea*eb+16*U*A*b0+TINY)*INF1; } }
static void axpy(Fn&r,double w,const Fn&a){ int n=MS.n;     // r += w*a
  CELLS{ double s=0; for(int k=0;k<=DEG;k++){ double p=w*a.c[k][i]; r.c[k][i]+=p; s+=std::fabs(p)+std::fabs(r.c[k][i]); }
    r.e[i]=(r.e[i]+std::fabs(w)*a.e[i]+8*U*s+TINY)*INF1; } }
static Iv integ(const Fn&f,Fn&F){ int n=MS.n; double v=0,E=0;   // F(t)=int_0^t f ; returns F(1)
  CELLS{ double h=MS.h[i],p1=h*f.c[0][i],p2=h*f.c[1][i]/2,p3=h*f.c[2][i]/3,p4=h*f.c[3][i]/4,p5=h*f.c[4][i]/5,p6=std::fabs(h*f.c[5][i]/6);
    double S=std::fabs(v)+std::fabs(p1)+std::fabs(p2)+std::fabs(p3)+std::fabs(p4)+std::fabs(p5), he=2*h*f.e[i];
    F.c[0][i]=v+(p1-p2+p3-p4+p5); F.c[1][i]=p1; F.c[2][i]=p2; F.c[3][i]=p3; F.c[4][i]=p4; F.c[5][i]=p5;
    F.e[i]=(E+p6+he+16*U*S+TINY)*INF1; v=v+2*(p1+p3+p5); E=(E+he+16*U*S+TINY)*INF1; }
  return {dn(v-E),up(v+E)}; }
static void integR(const Fn&f,Fn&F){ int n=MS.n; double v=0,E=0;   // F(t)=int_t^1 f, summed from the right
  for(int i=n-1;i>=0;i--){ double h=MS.h[i],p1=h*f.c[0][i],p2=h*f.c[1][i]/2,p3=h*f.c[2][i]/3,p4=h*f.c[3][i]/4,p5=h*f.c[4][i]/5,p6=std::fabs(h*f.c[5][i]/6);
    double S=std::fabs(v)+std::fabs(p1)+std::fabs(p2)+std::fabs(p3)+std::fabs(p4)+std::fabs(p5), he=2*h*f.e[i];
    F.c[0][i]=v+(p1+p2+p3+p4+p5); F.c[1][i]=-p1; F.c[2][i]=-p2; F.c[3][i]=-p3; F.c[4][i]=-p4; F.c[5][i]=-p5;   // v + P(1)-P(tau)
    F.e[i]=(E+p6+he+16*U*S+TINY)*INF1; v=v+2*(p1+p3+p5); E=(E+he+16*U*S+TINY)*INF1; } }
// range of f on cell i
static inline double flo(const Fn&f,int i){ return f.c[0][i]-(std::fabs(f.c[1][i])+std::max(0.0,-f.c[2][i])+std::fabs(f.c[3][i])+std::max(0.0,-f.c[4][i])+std::fabs(f.c[5][i])+f.e[i])*(1+1e-13)-4*U*std::fabs(f.c[0][i])-TINY; }
static inline double fhi(const Fn&f,int i){ return f.c[0][i]+(std::fabs(f.c[1][i])+std::max(0.0,f.c[2][i])+std::fabs(f.c[3][i])+std::max(0.0,f.c[4][i])+std::fabs(f.c[5][i])+f.e[i])*(1+1e-13)+4*U*std::fabs(f.c[0][i])+TINY; }
struct Jet{ Iv f,d,dd; };                                    // ranges of f,f',f'' on [0,s1]
static inline Jet operator*(const Jet&a,const Jet&b){ return {a.f*b.f,a.d*b.f+a.f*b.d,a.dd*b.f+Iv(2.0)*a.d*b.d+a.f*b.dd}; }
// ---- products over a multiset of branches: X,Y,Z and PX=sum X_{-j}I_A^j, PY=sum Y_{-j}I_B^j, PZ=sum Z_{-j}I_B^j
struct Prod{ Fn X,Y,Z,PX,PY,PZ; Jet jx,jy,jz; Iv sf; };
struct Branch{ Fn a,b,IA,IB; Fn x,y,z; Iv f; Jet jx,jy,jz; };  // x=1-a,y=1-b,z=1-a-b
static void unit(Prod&P){ setc(P.X,1);setc(P.Y,1);setc(P.Z,1);setc(P.PX,0);setc(P.PY,0);setc(P.PZ,0); Jet o{Iv(1.0),Iv(0.0),Iv(0.0)}; P.jx=P.jy=P.jz=o; P.sf=Iv(0.0); }
static void mulBranch(Prod&R,const Prod&P,const Branch&B){ static Fn t; 
  auto one=[&](Fn&X,Fn&PX,const Fn&X0,const Fn&PX0,const Fn&x,const Fn&I){ mul(X,X0,x); mul(PX,PX0,x); mul(t,X0,I); axpy(PX,1,t); };
  one(R.X,R.PX,P.X,P.PX,B.x,B.IA); one(R.Y,R.PY,P.Y,P.PY,B.y,B.IB); one(R.Z,R.PZ,P.Z,P.PZ,B.z,B.IB);
  R.jx=P.jx*B.jx; R.jy=P.jy*B.jy; R.jz=P.jz*B.jz; R.sf=P.sf+B.f; }
static void mulProd(Prod&R,const Prod&P,const Prod&Q){ static Fn t; // disjoint union
  auto one=[&](Fn&X,Fn&PX,const Fn&X0,const Fn&PX0,const Fn&x,const Fn&I){ mul(X,X0,x); mul(PX,PX0,x); mul(t,X0,I); axpy(PX,1,t); };
  one(R.X,R.PX,P.X,P.PX,Q.X,Q.PX); one(R.Y,R.PY,P.Y,P.PY,Q.Y,Q.PY); one(R.Z,R.PZ,P.Z,P.PZ,Q.Z,Q.PZ);
  R.jx=P.jx*Q.jx; R.jy=P.jy*Q.jy; R.jz=P.jz*Q.jz; R.sf=P.sf+Q.sf; }
static void addProd(Prod&R,double w,const Prod&P){ axpy(R.X,w,P.X);axpy(R.Y,w,P.Y);axpy(R.Z,w,P.Z);axpy(R.PX,w,P.PX);axpy(R.PY,w,P.PY);axpy(R.PZ,w,P.PZ);
  Iv W(w); auto j=[&](Jet&a,const Jet&b){ a.f=a.f+W*b.f;a.d=a.d+W*b.d;a.dd=a.dd+W*b.dd; }; j(R.jx,P.jx);j(R.jy,P.jy);j(R.jz,P.jz); R.sf=R.sf+W*P.sf; }
static Iv EM2(){ static const Iv v=iexp(Iv(-2.0)); return v; }
// a branch (or a linear combination of branches) as a one-element multiset, from the products at its root.
// lin=true: P is a difference; then x=-a, y=-b, z=-a-b and f without the constants.
static void rootOf(const Prod&P,Fn&a,Fn&b,Fn&IA,Fn&IB,Iv&f,bool lin){ static Fn t,g;
  integ(P.X,a); t=P.Y; axpy(t,-1,P.Z); integ(t,b);
  axpy(t,-1,P.PY); axpy(t,1,P.PZ); integR(t,IB);
  t=P.X; axpy(t,-1,P.Z); axpy(t,-1,P.PX); axpy(t,1,P.PZ); integR(t,IA);
  t=P.X; axpy(t,1,P.Y); axpy(t,-1,P.Z); axpy(t,-1,P.PX); axpy(t,-1,P.PY); axpy(t,1,P.PZ); Iv T=integ(t,g);
  f=T+P.sf; if(!lin) f=f+EM2()-Iv(1.0); }
static void makeBranch(const Prod&P,Branch&B){ rootOf(P,B.a,B.b,B.IA,B.IB,B.f,false);
  setc(B.x,1);axpy(B.x,-1,B.a); setc(B.y,1);axpy(B.y,-1,B.b); B.z=B.x;axpy(B.z,-1,B.b);
  Iv s(0.0,MS.s1); auto cl=[](Iv v){ return Iv(std::max(0.0,v.lo),std::min(1.0,v.hi)); };
  Iv da=cl(P.jx.f),db=cl(P.jy.f-P.jz.f),dda=P.jx.d,ddb=P.jy.d-P.jz.d; Iv ra=s*da,rb=s*db;
  B.jx={Iv(1.0)-ra,-da,-dda}; B.jy={Iv(1.0)-rb,-db,-ddb}; B.jz={Iv(1.0)-ra-rb,-da-db,-dda-ddb}; }
// ---- trees as strings of brackets
static std::vector<std::string> kids(const std::string&s){ std::vector<std::string> r; int d=0; size_t st=1; if(s.size()<2||s[0]!='('||s.back()!=')') abort();
  for(size_t i=1;i+1<s.size();i++){ if(s[i]=='('){ if(d==0) st=i; d++; } else if(s[i]==')'){ d--; if(d<0) abort(); if(d==0) r.push_back(s.substr(st,i-st+1)); } else abort(); } if(d) abort(); return r; }
static std::string join(std::vector<std::string> k){ std::sort(k.begin(),k.end(),[](const std::string&a,const std::string&b){ return a.size()!=b.size()?a.size()<b.size():a<b; }); std::string r="("; for(auto&x:k) r+=x; return r+")"; }
static std::string canon(const std::string&s){ auto k=kids(s); for(auto&x:k) x=canon(x); return join(k); }
static int nv(const std::string&s){ return (int)s.size()/2; }
static int leavesOf(const std::string&s){ int c=0; for(size_t i=0;i+1<s.size();i++) if(s[i]=='('&&s[i+1]==')') c++; return c; }
static std::map<std::string,Branch*> BR;
static const Branch& branch(const std::string&s){ auto it=BR.find(s); if(it!=BR.end()) return *it->second;
  auto k=kids(s); Prod*P=new Prod,*Q=new Prod; unit(*P); for(auto&x:k){ const Branch&b=branch(x); mulBranch(*Q,*P,b); std::swap(P,Q); }
  Branch*B=new Branch; makeBranch(*P,*B); delete P; delete Q; BR[s]=B; return *B; }
static std::string thread(int j,std::string e){ for(int i=0;i<j;i++) e="("+e+")"; return e; }   // j vertices of degree 2 above e
static std::vector<std::string> readE(){ // Section 6: the 15 exceptional trees
  auto p=[](int j){ return thread(j-1,"()"); }; auto T=[&](std::vector<int> v,std::vector<std::string> x=std::vector<std::string>()){ for(int j:v) x.push_back(p(j)); return join(x); };
  std::string e12=T({1,2}); std::vector<std::string> E={T({1,1}),e12,T({2,2}),T({1,1,2}),T({1,2,2}),T({2,2,2}),T({1,2,2,2}),T({1,1,2,2}),T({1,1,2,2,2}),T({1,2,2,2,2}),T({2,2,2,2}),T({1,1,2,2,2,2}),
    T({1},{e12}),T({2},{thread(2,e12)}),T({1},{thread(2,e12)})}; return E; }
