// Computer-assisted proof of a periodic orbit, by validated integration in time.
//
// Usage: orbit prove  FILE     run the proof for the orbit described in FILE
//        orbit refine FILE     non-rigorous Newton step(s), prints a better starting point
//        Build: g++ -O2 -ffp-contract=off -std=c++20 -o orbit orbit.cpp
//
// Method. The orbit is a zero of F(s,T) = phi_T(x0 + E s) - (x0 + E s), where phi is the
// flow and the columns of E span a hyperplane that is transverse to the flow at x0.
// phi and its derivative V are enclosed by a Taylor method with a remainder bound (a
// C^1 Lohner method). A Krawczyk test then proves that F has exactly one zero in a small box.
//
// All rigorous quantities are balls (midpoint, radius). The midpoint is a 128-bit float and
// the radius a double. Every operation enlarges the radius by more than its rounding error.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <string>
#include <vector>
#include <array>
#include <map>
#include <fstream>
#include <sstream>
#include <iostream>
#include <algorithm>
#include <functional>
using namespace std;
typedef _Float128 M;                      // GCC computes this in IEEE quadruple precision
static const double UM = 0x1p-112;       // twice the unit roundoff of M
static const double UP = 1 + 0x1p-48;    // covers the rounding of the short radius formulas
static const double TINY = 1e-300;
static inline double dabs(M a){ return fabs((double)a); }

struct B { M m; double r; B():m(0),r(0){} B(M a):m(a),r(0){} B(M a,double b):m(a),r(b){} };
static inline B operator+(const B&a,const B&b){ M m=a.m+b.m; return B(m,(a.r+b.r+dabs(m)*UM)*UP+TINY); }
static inline B operator-(const B&a){ return B(-a.m,a.r); }
static inline B operator-(const B&a,const B&b){ return a+(-b); }
static inline B operator*(const B&a,const B&b){
  M m=a.m*b.m;
  return B(m,(dabs(a.m)*b.r+dabs(b.m)*a.r+a.r*b.r+dabs(m)*UM)*UP+TINY); }
static inline double mag(const B&a){ return (dabs(a.m)+a.r)*UP+TINY; }     // upper bound of |a|
static inline double mig(const B&a){ double v=dabs(a.m)*(1-0x1p-48)-a.r*UP; return v>0?v*(1-0x1p-48):0; }
static B inv(const B&a){
  double lo=mig(a); if(lo<=0){ puts("FAIL: division by a ball containing zero"); exit(1);}
  M m=M(1)/a.m;                          // |1/x-1/m| <= r/(|x||m|)
  return B(m,(a.r/lo/(dabs(a.m)*(1-0x1p-48))+dabs(m)*UM)*UP*UP+TINY); }
static B ball(double r){ return B(0,r); }
static bool inside(const B&a,const B&b){ // a in the interior of b
  double d=dabs(a.m-b.m)*UP+(dabs(a.m)+dabs(b.m))*UM; return (d+a.r)*UP+TINY<b.r; }
static double upper(const B&a){ double v=(double)a.m; return v+(fabs(v)*0x1p-50+a.r)*UP+TINY; }
static double lower(const B&a){ return -upper(-a); }

typedef vector<B> Vec; typedef vector<Vec> Mat;   // Mat[i][j]
typedef vector<vector<M>> PM;                     // point matrix
static Mat zeros(int n,int k){ return Mat(n,Vec(k)); }
static Mat mul(const Mat&A,const Mat&C){ int n=A.size(),k=C.size(),q=C[0].size(); Mat R=zeros(n,q);
  for(int i=0;i<n;i++)for(int j=0;j<q;j++){ B s; for(int l=0;l<k;l++) s=s+A[i][l]*C[l][j]; R[i][j]=s;}
  return R; }
static Mat toMat(const PM&P){ Mat R=zeros(P.size(),P[0].size()); for(size_t i=0;i<P.size();i++)for(size_t j=0;j<P[0].size();j++)R[i][j]=B(P[i][j]); return R; }
static PM mids(const Mat&A){ PM R(A.size(),vector<M>(A[0].size())); for(size_t i=0;i<A.size();i++)for(size_t j=0;j<A[0].size();j++)R[i][j]=A[i][j].m; return R; }
static PM pinverse(PM A){ // approximate inverse, Gauss-Jordan
  int n=A.size(); PM I(n,vector<M>(n,M(0))); for(int i=0;i<n;i++)I[i][i]=1;
  for(int c=0;c<n;c++){ int p=c; for(int i=c;i<n;i++) if(dabs(A[i][c])>dabs(A[p][c]))p=i;
    swap(A[p],A[c]);swap(I[p],I[c]); M d=M(1)/A[c][c]; for(int j=0;j<n;j++){A[c][j]*=d;I[c][j]*=d;}
    for(int i=0;i<n;i++)if(i!=c){ M f=A[i][c]; for(int j=0;j<n;j++){A[i][j]-=f*A[c][j];I[i][j]-=f*I[c][j];}}}
  return I; }
// Enclosure of the exact inverse of a point matrix P. With E = I - A P and |E|<1 (row sums),
// inverse(P) = A + E A + E^2 A + ..., so the error after two terms is at most e^2/(1-e) max|A|.
static Mat rinverse(const PM&P){ int n=P.size(); Mat A=toMat(pinverse(P)),E=mul(A,toMat(P)); double e=0;
  for(int i=0;i<n;i++){ double s=0; for(int j=0;j<n;j++){ E[i][j]=B(i==j?1:0)-E[i][j]; s+=mag(E[i][j]);} e=max(e,s*UP);}
  if(!(e<0.5)){ puts("FAIL: matrix inverse"); exit(1);}
  double c=0; for(auto&r:A)for(auto&x:r)c=max(c,mag(x));
  Mat R=mul(E,A); for(int i=0;i<n;i++)for(int j=0;j<n;j++)R[i][j]=A[i][j]+R[i][j]+ball(e*e/(1-e)*c*UP*UP*UP);
  return R; }

// ---------------------------------------------------------------------------------- model
// x_i' = c_i + sum_j lin_ij x_j + sum_l g_il p_l, where p_l = (affine form) * (affine form).
struct Aff{ B c; vector<pair<int,int>> t; };      // constant plus (integer coefficient, index)
struct Prod{ Aff a,b; vector<pair<int,B>> to; };
struct Model{ int n; vector<vector<pair<int,B>>> lin; vector<Prod> pr; map<string,Aff> species; };
static B rat(const string&s){ size_t p=s.find('/'); auto num=[](const string&u){ return B(M(atoll(u.c_str()))); };
  return p==string::npos? num(s): num(s.substr(0,p))*inv(num(s.substr(p+1))); }
static Aff var(int i){ return Aff{B(),{{1,i}}}; }

static Model full(const vector<B>&k,B K,B P,B S){
  // coordinates 0..5 = x1,x3,x4,x5,x7,x9 ; equations (2) of the paper with (3) substituted
  Model m; m.n=6; m.lin.resize(6);
  Aff x1=var(0),x3=var(1),x4=var(2),x5=var(3),x7=var(4),x9=var(5);
  Aff x2{K,{{-1,1},{-1,2}}},x6{P,{{-1,4},{-1,5}}},x8{S,{{-1,0},{-1,1},{-1,2},{-1,3},{-1,4},{-1,5}}};
  m.lin[0]={{1,k[2]},{5,k[10]}}; m.lin[1]={{1,-(k[2]+k[3])}}; m.lin[2]={{1,k[3]},{2,-k[4]}};
  m.lin[3]={{2,k[4]},{4,k[6]}};  m.lin[4]={{4,-(k[6]+k[7])}}; m.lin[5]={{5,-(k[9]+k[10])}};
  m.pr={ {x1,x2,{{0,-k[1]},{1,k[1]}}}, {x5,x6,{{3,-k[5]},{4,k[5]}}}, {x8,x6,{{5,k[8]}}} };
  m.species={{"x1",x1},{"x2",x2},{"x3",x3},{"x4",x4},{"x5",x5},{"x6",x6},{"x7",x7},{"x8",x8},{"x9",x9}};
  return m; }
static Model limit(const vector<B>&k,B P,B S,bool driven){
  // K -> infinity: k1 x1 x2 = k2 x3 + k10 x9 and x1 = 0. Coordinates 0..4 = x3,x4,x5,x7,x9.
  // With driven=true, coordinates 5,6,7 carry the linearisation d7,d8,d9 of the
  // equations for x7,x8,x9 at given x5(t).
  Model m; m.n=driven?8:5; m.lin.resize(m.n);
  Aff x3=var(0),x4=var(1),x5=var(2),x7=var(3),x9=var(4);
  Aff x6{P,{{-1,3},{-1,4}}},x8{S,{{-1,0},{-1,1},{-1,2},{-1,3},{-1,4}}};
  m.lin[0]={{0,-k[3]},{4,k[10]}}; m.lin[1]={{0,k[3]},{1,-k[4]}}; m.lin[2]={{1,k[4]},{3,k[6]}};
  m.lin[3]={{3,-(k[6]+k[7])}}; m.lin[4]={{4,-(k[9]+k[10])}};
  m.pr={ {x5,x6,{{2,-k[5]},{3,k[5]}}}, {x8,x6,{{4,k[8]}}} };
  if(driven){ Aff d6{B(),{{-1,5},{-1,7}}},d8=var(6);
    m.lin[5]={{5,-(k[6]+k[7])}}; m.lin[6]={{5,k[7]},{7,k[9]}}; m.lin[7]={{7,-(k[9]+k[10])}};
    m.pr.push_back({x5,d6,{{5,k[5]}}});
    m.pr.push_back({x8,d6,{{6,-k[8]},{7,k[8]}}}); m.pr.push_back({x6,d8,{{6,-k[8]},{7,k[8]}}}); }
  m.species={{"x3",x3},{"x4",x4},{"x5",x5},{"x6",x6},{"x7",x7},{"x8",x8},{"x9",x9}};
  return m; }

static B aff(const Aff&f,const Vec&x,bool c){ B s=c?f.c:B(); for(auto&t:f.t) s= t.first>0? s+x[t.second]: s-x[t.second]; return s; }

// Taylor coefficients up to order p of the solution x(t) and of the matrix V(t), V'=Df(x)V.
struct Jet{ vector<Vec> x; vector<Mat> V; };
static Jet taylor(const Model&mo,const Vec&x0,const Mat*V0,int p){
  int n=mo.n,L=mo.pr.size(),q=V0?(*V0)[0].size():0; Jet J; J.x.push_back(x0); if(V0)J.V.push_back(*V0);
  vector<vector<B>> a(L),b(L); vector<vector<Vec>> va(L),vb(L);
  static vector<B> rec; while((int)rec.size()<=p+1) rec.push_back(rec.empty()?B():inv(B(M((int)rec.size()))));
  vector<Vec> col(q,Vec(n));
  for(int j=0;j<p;j++){
    const Vec&x=J.x[j]; Vec d(n);
    for(int i=0;i<n;i++)for(auto&t:mo.lin[i]) d[i]=d[i]+t.second*x[t.first];
    if(V0) for(int c=0;c<q;c++)for(int i=0;i<n;i++)col[c][i]=J.V[j][i][c];
    Mat dv; if(V0){ dv=zeros(n,q); for(int i=0;i<n;i++)for(auto&t:mo.lin[i])for(int c=0;c<q;c++) dv[i][c]=dv[i][c]+t.second*J.V[j][t.first][c]; }
    for(int l=0;l<L;l++){ const Prod&P=mo.pr[l];
      a[l].push_back(aff(P.a,x,j==0)); b[l].push_back(aff(P.b,x,j==0));
      B s; for(int i=0;i<=j;i++) s=s+a[l][i]*b[l][j-i];
      for(auto&t:P.to) d[t.first]=d[t.first]+t.second*s;
      if(V0){ Vec u(q),w(q); for(int c=0;c<q;c++){u[c]=aff(P.a,col[c],false);w[c]=aff(P.b,col[c],false);} va[l].push_back(u);vb[l].push_back(w);
        for(int c=0;c<q;c++){ B z; for(int i=0;i<=j;i++) z=z+va[l][i][c]*b[l][j-i]+a[l][i]*vb[l][j-i][c];
          for(auto&t:P.to) dv[t.first][c]=dv[t.first][c]+t.second*z; } } }
    for(int i=0;i<n;i++){ d[i]=d[i]*rec[j+1]; if(V0)for(int c=0;c<q;c++)dv[i][c]=dv[i][c]*rec[j+1]; }
    J.x.push_back(d); if(V0)J.V.push_back(dv);
  }
  return J; }

static const int ORDER=26;
static double TOL=1e-21;                 // aim for the size of the last Taylor term; affects step lengths only
// One step of length h (either sign). Finds W, VW with x(t) in W and V(t) in VW for all t
// between 0 and h, for every start in X and V(0)=I, and the remainder of order ORDER+1.
// Reason: if the Taylor polynomial over X plus the remainder over W lies in the interior of W,
// then the solution cannot reach the boundary of W before time h.
struct Step{ Vec W; Mat VW; Vec rx; Mat rV; };
static B at(const vector<B>&c,B h){ B s; for(int j=(int)c.size()-1;j>=0;j--) s=s*h+c[j]; return s; }
static bool rough(const Model&mo,const Jet&J,double h,Step&S){
  int n=mo.n,p=ORDER; vector<B> pw(p+2); double g=fabs(h),hp=1; // ranges of t^j
  for(int j=1;j<=p+1;j++){ hp=hp*g*UP; pw[j]= h>0? B(M(hp/2),hp/2*UP): (j%2? B(M(-hp/2),hp/2*UP):B(M(hp/2),hp/2*UP)); }
  Vec P(n); Mat PV=zeros(n,n);
  for(int i=0;i<n;i++){ P[i]=J.x[0][i]; for(int j=1;j<=p;j++)P[i]=P[i]+pw[j]*J.x[j][i];
    for(int c=0;c<n;c++){ PV[i][c]=J.V[0][i][c]; for(int j=1;j<=p;j++)PV[i][c]=PV[i][c]+pw[j]*J.V[j][i][c]; } }
  Vec W=P; Mat VW=PV;
  for(int i=0;i<n;i++){ W[i].r=W[i].r*(1+1e-6)+1e-24; for(int c=0;c<n;c++)VW[i][c].r=VW[i][c].r*(1+1e-6)+1e-14; }
  for(int tries=0;tries<4;tries++){
    Jet R=taylor(mo,W,&VW,p+1); bool ok=true; Vec N(n); Mat NV=zeros(n,n);
    for(int i=0;i<n;i++){ N[i]=P[i]+pw[p+1]*R.x[p+1][i]; if(!inside(N[i],W[i]))ok=false;
      for(int c=0;c<n;c++){ NV[i][c]=PV[i][c]+pw[p+1]*R.V[p+1][i][c]; if(!inside(NV[i][c],VW[i][c]))ok=false; } }
    if(ok){ S.W=W;S.VW=VW; B e(M(1)); for(int j=0;j<=p;j++)e=e*B(M(h)); S.rx=Vec(n);S.rV=zeros(n,n);
      for(int i=0;i<n;i++){ S.rx[i]=e*R.x[p+1][i]; for(int c=0;c<n;c++)S.rV[i][c]=e*R.V[p+1][i][c]; } return true; }
    for(int i=0;i<n;i++){ W[i]=N[i]; W[i].r=W[i].r*(1+1e-3)+1e-24; for(int c=0;c<n;c++){VW[i][c]=NV[i][c];VW[i][c].r=VW[i][c].r*(1+1e-3)+1e-14;} }
    if(!(mag(W[0])<1e30)) return false;
  }
  return false; }

// Orthonormal basis from the columns of A, longest first after weighting. Not rigorous:
// the result is only used as a coordinate system, and its inverse is enclosed.
static PM basis(const Mat&A,const vector<double>&w){ int n=A.size(); vector<pair<double,int>> o;
  for(int j=0;j<n;j++){ double s=0; for(int i=0;i<n;i++)s+=pow((double)A[i][j].m,2); o.push_back({-sqrt(s)*(w[j]+1e-300),j}); }
  sort(o.begin(),o.end()); vector<vector<double>> q;
  auto add=[&](vector<double> v){ double n0=0; for(double z:v)n0+=z*z; n0=sqrt(n0); if(!(n0>0))return; for(double&z:v)z/=n0;
    for(int r=0;r<2;r++)for(auto&u:q){ double d=0; for(int i=0;i<n;i++)d+=u[i]*v[i]; for(int i=0;i<n;i++)v[i]-=d*u[i]; }
    double s=0; for(double z:v)s+=z*z; s=sqrt(s); if(s<1e-9)return; for(double&z:v)z/=s;
    for(auto&u:q){ double d=0; for(int i=0;i<n;i++)d+=u[i]*v[i]; for(int i=0;i<n;i++)v[i]-=d*u[i]; }
    q.push_back(v); };
  for(auto&t:o){ vector<double> v(n); for(int i=0;i<n;i++)v[i]=(double)A[i][t.second].m; add(v); }
  for(int e=0;e<n&&(int)q.size()<n;e++){ vector<double> v(n,0.0); v[e]=1; add(v); }
  PM Q(n,vector<M>(n)); for(int i=0;i<n;i++)for(int j=0;j<n;j++)Q[i][j]=M(q[j][i]); return Q; }

struct Range{ map<string,pair<double,double>> r; };
struct Flow{ Vec X; Mat V; B T0; vector<array<double,3>> x5; int steps; };   // x5: length of step, lower, upper

// Flow of the set { m + C r0 }, r0 a box, up to time T0 (the exact sum of the steps, near Tgoal).
static Flow run(const Model&mo,const vector<M>&start,const PM&C0,const Vec&r0,M Tgoal,Range*rg,const vector<double>*fixed,vector<double>*used){
  int n=mo.n; vector<M> m=start; PM C=C0; PM Q(n,vector<M>(n,M(0))); for(int i=0;i<n;i++)Q[i][i]=1; PM QV=Q;
  Vec r(n); PM D=Q; Mat R=zeros(n,n); Mat I=toMat(D); Flow F; F.T0=B(); F.steps=0;
  for(int step=0;;step++){
    double left=(double)(Tgoal-F.T0.m);      // time still to go
    if(fixed? step>=(int)fixed->size() : left<1e-25) break;
    Mat Cb=toMat(C),Qb=toMat(Q); Vec X(n),pt(n);
    for(int i=0;i<n;i++){ B s(m[i]); pt[i]=s; for(size_t j=0;j<r0.size();j++)s=s+Cb[i][j]*r0[j]; for(int j=0;j<n;j++)s=s+Qb[i][j]*r[j]; X[i]=s; }
    // the box X contains the point m, since r0 and r contain 0
    Jet J=taylor(mo,X,&I,ORDER),Jm=taylor(mo,pt,nullptr,ORDER); double h;
    if(fixed) h=(*fixed)[step]; else { double c=0; for(auto&row:J.V[ORDER])for(auto&z:row)c=max(c,mag(z)); h=pow(TOL/c,1.0/ORDER); if(h>left)h=left; else if(2*h>left)h=left/2; }
    Step S; int k=0; while(!rough(mo,J,h,S)){ if(fixed||++k>8){puts("FAIL: no enclosure for a step");exit(1);} h/=2; }
    if(used)used->push_back(h);
    B hb{M(h)}; Mat G=zeros(n,n); Vec P(n);
    for(int i=0;i<n;i++){ vector<B> c; for(int j=0;j<=ORDER;j++)c.push_back(Jm.x[j][i]); P[i]=at(c,hb)+S.rx[i];
      for(int l=0;l<n;l++){ c.clear(); for(int j=0;j<=ORDER;j++)c.push_back(J.V[j][i][l]); G[i][l]=at(c,hb)+S.rV[i][l]; } }
    if(rg) for(auto&s:mo.species){ B v=aff(s.second,S.W,true); auto it=rg->r.find(s.first); double a=lower(v),b=upper(v);
      if(it==rg->r.end())rg->r[s.first]={a,b}; else {it->second.first=min(it->second.first,a);it->second.second=max(it->second.second,b);} }
    { B v=aff(mo.species.at("x5"),S.W,true); F.x5.push_back({h,lower(v),upper(v)}); }
    // new centre and coordinates for x
    Mat GC=mul(G,Cb),GQ=mul(G,Qb); vector<double> w(n); for(int j=0;j<n;j++)w[j]=r[j].r;
    PM Q2=basis(GQ,w); Mat Qi=rinverse(Q2); vector<M> m2(n); Mat e=zeros(n,1);
    for(int i=0;i<n;i++){ m2[i]=P[i].m; e[i][0]=P[i]-B(m2[i]); }
    PM C2=mids(GC); for(int i=0;i<n;i++)for(size_t j=0;j<r0.size();j++)e[i][0]=e[i][0]+(GC[i][j]-B(C2[i][j]))*r0[j];
    Mat e2=mul(Qi,e),H=mul(Qi,GQ); Vec r2(n);
    for(int i=0;i<n;i++){ B s=e2[i][0]; for(int j=0;j<n;j++)s=s+H[i][j]*r[j]; r2[i]=ball(mag(s)); }
    // V = D + QV R
    Mat GD=mul(G,toMat(D)),GV=mul(G,toMat(QV)); for(int j=0;j<n;j++){ w[j]=0; for(int c=0;c<n;c++)w[j]=max(w[j],mag(R[j][c])); }
    PM QV2=basis(GV,w); Mat QVi=rinverse(QV2); PM D2=mids(GD); Mat E=GD; for(int i=0;i<n;i++)for(int j=0;j<n;j++)E[i][j]=GD[i][j]-B(D2[i][j]);
    Mat A1=mul(QVi,E),A2=mul(mul(QVi,GV),R); for(int i=0;i<n;i++)for(int j=0;j<n;j++)R[i][j]=ball(mag(A1[i][j]+A2[i][j]));
    m=m2;C=C2;Q=Q2;r=r2;D=D2;QV=QV2; F.T0=F.T0+hb; F.steps++;
  }
  Mat Cb=toMat(C),Qb=toMat(Q); F.X=Vec(n); for(int i=0;i<n;i++){ B s(m[i]); for(size_t j=0;j<r0.size();j++)s=s+Cb[i][j]*r0[j]; for(int j=0;j<n;j++)s=s+Qb[i][j]*r[j]; F.X[i]=s; }
  Mat Z=mul(toMat(QV),R); F.V=zeros(n,n); for(int i=0;i<n;i++)for(int j=0;j<n;j++)F.V[i][j]=B(D[i][j])+Z[i][j];
  return F; }

static string str(M a,int d=34){ // decimal output, for refine only
  string s; if(a<0){s="-";a=-a;} int e=0; if(a==0) return "0"; while(a>=10){a/=10;e++;} while(a<1){a*=10;e--;}
  for(int i=0;i<d;i++){ int g=(int)a; s+=char('0'+g); if(i==0)s+='.'; a=(a-g)*10; } return s+"e"+to_string(e); }
static M parse(const string&s){ // any nearby point is good enough
  M v=0; int e=0,sg=1; size_t i=0; bool dot=false; if(s[0]=='-'){sg=-1;i=1;}
  for(;i<s.size();i++){ if(s[i]=='.')dot=true; else if(s[i]=='e'){e+=atoi(s.c_str()+i+1);break;} else { v=v*10+(s[i]-'0'); if(dot)e--; } }
  M p=1; for(int j=0;j<abs(e);j++)p*=10; return e<0? sg*v/p: sg*v*p; }

int main(int argc,char**argv){
  if(argc<3){puts("usage: orbit prove|refine FILE");return 2;} bool prove=string(argv[1])=="prove";
  ifstream in(argv[2]); map<string,vector<string>> d; string line; while(getline(in,line)){ if(line.empty()||line[0]=='#')continue; stringstream ss(line); string k,v; ss>>k; while(ss>>v)d[k].push_back(v); }
  vector<B> k(1); for(auto&s:d["rates"])k.push_back(rat(s)); if(k.size()!=11){puts("FAIL: rates");return 1;}
  bool isfull=d["system"][0]=="full"; vector<B> tot; for(auto&s:d["totals"])tot.push_back(rat(s));
  Model mo=isfull? full(k,tot[0],tot[1],tot[2]): limit(k,tot[0],tot[1],false); int n=mo.n;
  if(d.count("tolerance")) TOL=atof(d["tolerance"][0].c_str());
  vector<M> x0; for(auto&s:d["start"])x0.push_back(parse(s)); M T=parse(d["period"][0]);
  if((int)x0.size()!=n){puts("FAIL: start");return 1;}
  auto field=[&](const Vec&x){ return taylor(mo,x,nullptr,1).x[1]; };
  auto hyper=[&](const vector<M>&x){ // n-1 coordinate directions, leaving out the one where the field is largest relative to x
    Vec p; for(M a:x)p.push_back(B(a)); Vec f=field(p); int b=0; double best=-1; for(int i=0;i<n;i++){ double v=dabs(f[i].m)/(1e-9+dabs(x[i])); if(v>best){best=v;b=i;} }
    PM E(n,vector<M>(n-1,M(0))); int c=0; for(int i=0;i<n;i++)if(i!=b)E[i][c++]=1; return E; };
  auto derivative=[&](const Mat&V,const PM&E,const Vec&f){ // DF = [ (V-I)E | f ]
    Mat A=V; for(int i=0;i<n;i++)A[i][i]=A[i][i]-B(M(1)); Mat Z=mul(A,toMat(E)); for(int i=0;i<n;i++)Z[i].push_back(f[i]); return Z; };

  if(!prove){
    for(int it=0;it<(argc>3?atoi(argv[3]):8);it++){ vector<double> hs; Flow F=run(mo,x0,PM(n,vector<M>(0)),Vec(),T,nullptr,nullptr,&hs);
      PM E=hyper(x0); Vec fe=field(F.X); M dt=T-F.T0.m; vector<M> res(n); double nr=0; for(int i=0;i<n;i++){ res[i]=F.X[i].m+dt*fe[i].m-x0[i]; nr=max(nr,dabs(res[i])); }
      PM A=pinverse(mids(derivative(F.V,E,fe))); vector<M> z(n,M(0)); double nz=0; for(int i=0;i<n;i++){for(int j=0;j<n;j++)z[i]-=A[i][j]*res[j]; nz=max(nz,dabs(z[i]));}
      fprintf(stderr,"steps %d residual %.3e correction %.3e V11 radius %.1e T %.12f\n",F.steps,nr,nz,F.V[0][0].r,(double)T);
      double damp=1; M c=M(damp); for(int i=0;i<n;i++)for(int j=0;j<n-1;j++)x0[i]+=c*E[i][j]*z[j]; T+=c*z[n-1]; if(nz<1e-24)break; }
    printf("start"); for(M a:x0)printf(" %s",str(a).c_str()); printf("\nperiod %s\n",str(T).c_str()); return 0; }

  // ------------------------------------------------------------------------------ proof
  PM E=hyper(x0); PM none(n,vector<M>(0)); vector<double> hs;
  Flow P=run(mo,x0,none,Vec(),T,nullptr,nullptr,&hs);          // the single starting point
  // The approximate zero is z0=(0,T0). Coordinates: (s,T)=z0+A w with A an approximate inverse of DF.
  Mat DF0=derivative(P.V,E,field(P.X)); PM A=pinverse(mids(DF0)); Vec F0(n); double base=0;
  for(int i=0;i<n;i++){ F0[i]=P.X[i]-B(x0[i]); base=max(base,mag(F0[i])); }
  double rho=d.count("radius")? atof(d["radius"][0].c_str()): 4*base; Vec w(n,ball(rho));
  PM C0(n,vector<M>(n,M(0))); for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int l=0;l<n-1;l++)C0[i][j]+=E[i][l]*A[l][j];
  // E is made of 0 and 1, one entry per column, so C0 = E A without rounding
  double delta=0; for(int j=0;j<n;j++)delta+=mag(B(A[n-1][j])*ball(rho)); delta*=UP*UP;
  Range rg; Flow F=run(mo,x0,C0,w,T,&rg,&hs,nullptr);
  // extend to all times T0-delta..T0+delta
  Mat I=zeros(n,n); for(int i=0;i<n;i++)I[i][i]=B(M(1)); Step Sf,Sb; Jet J=taylor(mo,F.X,&I,ORDER);
  if(!rough(mo,J,delta,Sf)||!rough(mo,J,-delta,Sb)){puts("FAIL: end step");return 1;}
  Vec W(n); Mat VW=zeros(n,n); auto hull=[](const B&a,const B&b){ M m=(a.m+b.m)/2; double r=max(dabs(a.m-m)+a.r,dabs(b.m-m)+b.r); return B(m,(r+dabs(m)*UM*4)*UP*UP+TINY); };
  for(int i=0;i<n;i++){ W[i]=hull(Sf.W[i],Sb.W[i]); for(int j=0;j<n;j++)VW[i][j]=hull(Sf.VW[i][j],Sb.VW[i][j]); }
  for(auto&s:mo.species){ B v=aff(s.second,W,true); auto&p=rg.r[s.first]; p.first=min(p.first,lower(v)); p.second=max(p.second,upper(v)); }
  Mat VT=mul(VW,F.V),DF=derivative(VT,E,field(W)),Z=mul(DF,toMat(A)); double q=0; bool ok=true;
  for(int i=0;i<n;i++){ double s=0; for(int j=0;j<n;j++)s+=mag(B(M(i==j?1:0))-Z[i][j]); s*=UP; q=max(q,s); if(!((mag(F0[i])+s*rho)*UP<rho))ok=false; }
  printf("system %s, %d steps, period in %s +- %.2e\n",d["system"][0].c_str(),F.steps,str(F.T0.m,30).c_str(),delta*1.01+1e-26);
  printf("Krawczyk: |F(z0)| <= %.3e, |I - DF A| <= %.4f, box radius %.3e : %s\n",base,q,rho,ok?"INCLUDED":"NOT INCLUDED");
  if(!ok){puts("FAIL: the test is inconclusive");return 1;}
  if(!(q<1)){puts("FAIL");return 1;}
  Vec s0(n); for(int i=0;i<n;i++){ B s(x0[i]); for(int j=0;j<n;j++)s=s+B(C0[i][j])*w[j]; s0[i]=s; }
  Vec f0=field(s0); bool nz=false; for(auto&z:f0)if(mig(z)>0)nz=true;
  if(!nz||!(lower(F.T0)>delta)){puts("FAIL: orbit might be constant");return 1;}
  puts("Exactly one periodic orbit with its starting point and period in this box. It is not constant.");
  double worst=1e300; for(auto&p:rg.r){ printf("  %s between %.6g and %.6g\n",p.first.c_str(),p.second.first*(1-1e-5),p.second.second*(1+1e-5)); worst=min(worst,p.second.first);}
  if(!(worst>0)){puts("FAIL: positivity");return 1;} puts("All concentrations stay positive on the whole orbit.");

  // Floquet multipliers. V has the eigenvalue 1. Take P0 = (two leading eigenvectors, complement) and use Gershgorin discs.
  { PM V=mids(VT); auto lead=[&](bool tr){ // two leading eigenvectors by subspace iteration
      vector<vector<M>> u(2,vector<M>(n)); for(int i=0;i<n;i++){u[0][i]=1+i*i;u[1][i]=(i%2?1:-1)*(2+i);}
      auto app=[&](const vector<M>&v){ vector<M> r2(n,M(0)); for(int i=0;i<n;i++)for(int j=0;j<n;j++)r2[i]+=(tr?V[j][i]:V[i][j])*v[j]; return r2; };
      auto dot=[&](const vector<M>&a,const vector<M>&b){ M s=0; for(int i=0;i<n;i++)s+=a[i]*b[i]; return s; };
      M a=0,b=0,c=0,e=0; for(int it=0;it<200;it++){ // basis kept roughly orthonormal
        for(int g=0;g<2;g++){ if(g)for(int rr=0;rr<2;rr++){ M z=dot(u[0],u[1])/dot(u[0],u[0]); for(int i=0;i<n;i++)u[1][i]-=z*u[0][i]; } M s=M(1/sqrt((double)dot(u[g],u[g]))); for(auto&z:u[g])z*=s; }
        auto p=app(u[0]),q2=app(u[1]); M n0=dot(u[0],u[0]),n1=dot(u[1],u[1]); a=dot(u[0],p)/n0;b=dot(u[0],q2)/n0;c=dot(u[1],p)/n1;e=dot(u[1],q2)/n1; if(it<199){u[0]=p;u[1]=q2;} }
      M tr2=a+e,det=a*e-b*c; M mu=1; { double disc=(double)(tr2*tr2/4-det); if(disc<0) return make_pair(vector<vector<M>>(),M(0)); M s=M(sqrt(disc)); for(int i=0;i<6;i++) if(s!=0) s=(s+(tr2*tr2/4-det)/s)/2; M l1=tr2/2+s,l2=tr2/2-s; mu= dabs(l1-1)>dabs(l2-1)?l1:l2; }
      vector<vector<M>> out; for(M l:{tr2-mu,mu}){ M p=b,q3=l-a; if(dabs(b)+dabs(l-a)<dabs(c)+dabs(l-e)){p=l-e;q3=c;} vector<M> v(n); for(int i=0;i<n;i++)v[i]=p*u[0][i]+q3*u[1][i]; double m1=0; for(M z:v)m1=max(m1,dabs(z)); for(M&z:v)z/=M(m1); out.push_back(v);} return make_pair(out,mu); };
    auto R1=lead(false),L1=lead(true);
    if(R1.first.empty()||L1.first.empty()) puts("Multipliers: no statement."); else {
      // complement: kernel of the two left vectors
      vector<vector<double>> on; auto add=[&](vector<double> v,bool keep){ for(int r2=0;r2<3;r2++){ for(auto&u:on){ double s=0; for(int i=0;i<n;i++)s+=u[i]*v[i]; for(int i=0;i<n;i++)v[i]-=s*u[i]; } double s=0; for(double z:v)s+=z*z; s=sqrt(s); if(r2==0&&s<0.2&&!keep)return false; for(double&z:v)z/=s; } on.push_back(v); return true; };
      for(auto&l:L1.first){ vector<double> v; double s=0; for(M z:l){v.push_back((double)z);s+=(double)z*(double)z;} for(double&z:v)z/=sqrt(s); add(v,true);} 
      for(int e=0;e<n&&(int)on.size()<n;e++){ vector<double> v(n,0.0); v[e]=1; add(v,false);} 
      if((int)on.size()==n){ PM P0(n,vector<M>(n)); for(int i=0;i<n;i++){P0[i][0]=R1.first[0][i];P0[i][1]=R1.first[1][i];for(int j=2;j<n;j++)P0[i][j]=M(on[j][i]);}
        Mat G=mul(mul(rinverse(P0),VT),toMat(P0));
        // The block of the last n-2 coordinates and the couplings: scale the last coordinates by t
        bool done=false; for(double sc:{1.0,1e-3,1e3,1e-6,1e6}){ vector<double> rad(n); for(int i=0;i<n;i++){ double s=0; for(int j=0;j<n;j++)if(j!=i)s+=mag(G[i][j])*((j>=2?sc:1)/(i>=2?sc:1))*UP; rad[i]=s*UP*UP; }
          double rest=0; for(int i=2;i<n;i++)rest=max(rest,mag(G[i][i])+rad[i]); double c0=(double)G[0][0].m,r00=(rad[0]+G[0][0].r)*UP+1e-14,c1=(double)G[1][1].m,r11=(rad[1]+G[1][1].r)*UP+1e-14;
          bool sep=fabs(c0-c1)>(r00+r11)*UP&&fabs(1-c1)>r11&&rest<fabs(c1)-r11&&rest<c0-r00&&rest<1;
          if(sep){ printf("Multipliers: 1 (simple), one in %.16g +- %.1e, the others of modulus at most %.3g.\n",c1,r11*1.06+1e-15,rest*1.01);
            puts(c1-r11>1?"The orbit is UNSTABLE.":(c1+r11<1&&c1-r11>-1?"The orbit is ATTRACTING (exponentially, with asymptotic phase).":"No statement on stability.")); done=true; break; } }
        if(!done)puts("Multipliers: no statement."); } else puts("Multipliers: no statement."); } }

  // x5 has no period T/m with m>1: for some level c, x5 > c somewhere, but only in an arc shorter than T/2.
  { auto&v=F.x5; double hi=0,lo=1e300; for(auto&s:v){hi=max(hi,s[1]);lo=min(lo,s[2]);} bool good=false; double Tt=(double)F.T0.m;
    for(int g=1;g<20&&!good;g++){ double c=lo+(hi-lo)*g/20; double runlen=0,best=0; bool some=false; for(int rep=0;rep<2;rep++)for(auto&s:v){ if(s[1]>c)some=true; if(s[2]<=c){runlen+=s[0];best=max(best,runlen);} else runlen=0; }
      if(some&&best>Tt/2+1e-6+4*delta&&best<Tt*0.999){ good=true; printf("x5 exceeds %.6g only in an arc of length < %.4f = less than half the period, so the period of x5 is the period of the orbit.\n",c,Tt-best+1e-6);} }
    if(!good)puts("x5: no statement on the least period."); }

  if(!isfull&&d.count("driven")){ // linearised equations for x7,x8,x9 at given x5
    Model md=limit(k,tot[0],tot[1],true); vector<M> y=x0; y.resize(8,M(0)); PM C1=C0; C1.resize(8,vector<M>(n,M(0)));
    Flow G=run(md,y,C1,w,T,nullptr,nullptr,nullptr); vector<M> dummy; Mat I8=zeros(8,8); for(int i=0;i<8;i++)I8[i][i]=B(M(1));
    Jet J8=taylor(md,G.X,&I8,ORDER); Step a,b; double dd=(delta+dabs(G.T0.m-F.T0.m)+F.T0.r+G.T0.r)*UP+1e-25; if(!rough(md,J8,dd,a)||!rough(md,J8,-dd,b)){puts("FAIL: end step");return 1;}
    Mat H=zeros(8,8); for(int i=0;i<8;i++)for(int j=0;j<8;j++)H[i][j]=hull(a.VW[i][j],b.VW[i][j]); H=mul(H,G.V);
    Mat U=zeros(3,3); for(int i=0;i<3;i++)for(int j=0;j<3;j++)U[i][j]=H[5+i][5+j]-B(M(i==j?1:0));
    PM Ui=pinverse(mids(U)); Mat Y=mul(U,toMat(Ui)); double e=0; for(int i=0;i<3;i++){double s=0;for(int j=0;j<3;j++)s+=mag(B(M(i==j?1:0))-Y[i][j]);e=max(e,s*UP);} 
    printf("Driven equations for (x7,x8,x9): monodromy U with |I-(U-I)R| <= %.3e",e); if(!(e<1)){puts(" FAIL");return 1;} puts(", so U-I is invertible and there is no nonzero periodic solution.");
    double nU=0; for(int i=0;i<3;i++){double s=0;for(int j=0;j<3;j++)s+=mag(H[5+i][5+j]);nU=max(nU,s);} printf("  (row-sum norm of U: %.6g)\n",nU); }
  puts("PROVED"); return 0; }
