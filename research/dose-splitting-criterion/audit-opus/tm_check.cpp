// Referee's own certificate for the N=2 examples. Shares no code or method step with checks/*.
// Method: Taylor model in the edge parameter. On a cell the state (n1,n2)(t;s), s in [-1,1], is a polynomial in s of
// degree G with exact double coefficients plus an error bound d_i valid for every s. One time step = Taylor series in t with
// coefficients in the ring of polynomials in s (interval coefficients), Lagrange remainder on a Picard box, and old errors moved by
// the comparison system d' <= M d, M = Jacobian with |off-diagonal| (Metzler), bounded over the box.
// Build: g++ -std=c++17 -O2 -ffp-contract=off -o tm tm_check.cpp     Run: ./tm r1 r2 g1 g2 a1 a2 n0a n0b n0den T D1 D2 p1 p2 bound [mut]
// all coefficients are given as integers over 1e6; D over 1000; bound over 1e7; beta=alpha/3, window 1/50, cap=total=3, K=1.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
using namespace std;
static double dn(double a){return nextafter(a,-INFINITY);} static double up(double a){return nextafter(a,INFINITY);}
struct I{double l,h;I(double a=0):l(a),h(a){}I(double a,double b):l(a),h(b){}};
static I operator+(I a,I b){return I(dn(a.l+b.l),up(a.h+b.h));} static I operator-(I a,I b){return I(dn(a.l-b.h),up(a.h-b.l));}
static I operator*(I a,I b){double p=a.l*b.l,q=a.l*b.h,r=a.h*b.l,s=a.h*b.h;return I(dn(min({p,q,r,s})),up(max({p,q,r,s})));}
static I Q(double n,double d){return I(dn(n/d),up(n/d));} static double mag(I a){return max(fabs(a.l),fabs(a.h));}
static I hull(I a,I b){return I(min(a.l,b.l),max(a.h,b.h));} static bool in(I a,I b){return a.l>=b.l&&a.h<=b.h;}
const int G=8,P=12;
struct TP{I c[G+1];};                                  // polynomial in s with interval coefficients
static TP operator+(const TP&a,const TP&b){TP r;for(int i=0;i<=G;i++)r.c[i]=a.c[i]+b.c[i];return r;}
static TP operator-(const TP&a,const TP&b){TP r;for(int i=0;i<=G;i++)r.c[i]=a.c[i]-b.c[i];return r;}
static TP operator*(const I&k,const TP&b){TP r;for(int i=0;i<=G;i++)r.c[i]=k*b.c[i];return r;}
static bool zero(I a){return a.l==0&&a.h==0;}
static TP operator*(const TP&a,const TP&b){TP r;double e=0;for(int i=0;i<=G;i++)if(!zero(a.c[i]))for(int j=0;j<=G;j++)if(!zero(b.c[j])){
  I t=a.c[i]*b.c[j]; if(i+j<=G)r.c[i+j]=r.c[i+j]+t; else e=up(e+mag(t));} r.c[0]=r.c[0]+I(-e,e);return r;}
static TP cst(I a){TP r;r.c[0]=a;return r;}
static I rng(const TP&a){double e=0;for(int i=1;i<=G;i++)e=up(e+mag(a.c[i]));return a.c[0]+I(-e,e);} // over |s|<=1
struct Pr{I r[2],g[2],a[2],b[2],n0[2];int T;double p[2];}; static Pr q; static int mut=0;
struct St{TP x[2];double d[2];};
// right side, scale sc for the growth/exchange part, dose D (polynomial in s) with local window time s0+tau
template<class R> struct Fld{ R k0[2],k1[2]; I rs[2],gs[2]; };
static bool step(St&S,double h,I sc,bool on,const TP&D,I s0){
  Fld<TP> F; TP DD=D*D; for(int i=0;i<2;i++){F.rs[i]=sc*q.r[i];F.gs[i]=sc*q.g[i];F.k0[i]=cst(F.rs[i]-F.gs[i]);F.k1[i]=cst(I(0));
    if(on){F.k0[i]=F.k0[i]-(q.a[i]*D+(I(2)*q.b[i]*s0)*DD);F.k1[i]=cst(I(0))-(I(2)*q.b[i])*DD;}}
  // series in t of the polynomial flow
  vector<TP> X[2]; for(int i=0;i<2;i++){X[i].resize(P+1);X[i][0]=S.x[i];}
  for(int k=0;k<P;k++)for(int i=0;i<2;i++){TP f=F.k0[i]*X[i][k]+F.gs[1-i]*X[1-i][k]; if(k)f=f+F.k1[i]*X[i][k-1];
    TP u;for(int j=0;j<=k;j++)u=u+X[i][j]*(X[0][k-j]+X[1][k-j]); f=f-F.rs[i]*u; X[i][k+1]=Q(1,k+1)*f;}
  // Picard box (intervals) containing the exact and the polynomial trajectories on [0,h]
  I k0b[2],k1b[2],v[2],B[2]; I H(0,h);
  for(int i=0;i<2;i++){k0b[i]=rng(F.k0[i])+H*rng(F.k1[i]);k1b[i]=rng(F.k1[i]);v[i]=rng(S.x[i])+I(-S.d[i],S.d[i]);}
  auto f=[&](int i,const I*b){return (k0b[i]-F.rs[i]*(b[0]+b[1]))*b[i]+F.gs[1-i]*b[1-i];};
  for(int i=0;i<2;i++){I t=v[i]+H*f(i,v);double e=1e-9+.05*(t.h-t.l);B[i]=I(t.l-e,t.h+e);}
  bool ok=false;for(int it=0;it<15&&!ok;it++){I N[2];for(int i=0;i<2;i++)N[i]=v[i]+H*f(i,B);ok=in(N[0],B[0])&&in(N[1],B[1]);
    if(!ok)for(int i=0;i<2;i++){I t=hull(N[i],B[i]);double e=.1*(t.h-t.l);B[i]=I(t.l-e,t.h+e);}}
  if(!ok||!(mag(B[0])<50&&mag(B[1])<50))return false;
  // Lagrange remainder: coefficient P+1 with box start; k0 at any time in the step is k0b, k1 the same
  vector<I> Y[2];for(int i=0;i<2;i++){Y[i].resize(P+2);Y[i][0]=B[i];}
  for(int k=0;k<=P;k++)for(int i=0;i<2;i++){I g=k0b[i]*Y[i][k]+F.gs[1-i]*Y[1-i][k];if(k)g=g+k1b[i]*Y[i][k-1];
    I u;for(int j=0;j<=k;j++)u=u+Y[i][j]*(Y[0][k-j]+Y[1][k-j]);Y[i][k+1]=Q(1,k+1)*(g-F.rs[i]*u);}
  double hp=1;for(int k=0;k<=P;k++)hp=up(hp*h);
  // comparison matrix
  double M[2][2];for(int i=0;i<2;i++){M[i][i]=(k0b[i]-F.rs[i]*(I(2)*B[i]+B[1-i])).h;M[i][1-i]=mag(F.gs[1-i]-F.rs[i]*B[i]);}
  if(mut==7){M[0][1]=M[1][0]=0;}
  double c=max(0.,max(-M[0][0],-M[1][1]));double A[2][2]={{up(up(M[0][0]+c)*h),up(M[0][1]*h)},{up(M[1][0]*h),up(up(M[1][1]+c)*h)}};
  for(auto&r:A)for(double&z:r)z=max(z,0.);
  double nrm=max(up(A[0][0]+A[0][1]),up(A[1][0]+A[1][1])); if(nrm>.9)return false;
  double t[2]={S.d[0],S.d[1]},sum[2]={t[0],t[1]};
  for(int k=1;k<=16;k++){double z0=up(up(up(A[0][0]*t[0])+up(A[0][1]*t[1]))/k),z1=up(up(up(A[1][0]*t[0])+up(A[1][1]*t[1]))/k);t[0]=z0;t[1]=z1;sum[0]=up(sum[0]+z0);sum[1]=up(sum[1]+z1);}
  double tail=up(max(t[0],t[1])*1.0);sum[0]=up(sum[0]+tail);sum[1]=up(sum[1]+tail); // ratio <=.9/17: tail < last term
  double ec=1; {I E(1),tt(1);double z=c*h; I Z=I(dn(z),up(z)); if(z<1e-300)E=I(1);else{ // e^{-ch} from above: 1/partial sum of e^{ch}
     for(int k=1;k<=30;k++){tt=tt*Z*Q(1,k);E=E+tt;} } ec=up(1/E.l);} // partial sum is a lower bound of e^{ch}
  for(int i=0;i<2;i++){TP r=X[i][P];for(int k=P-1;k>=0;k--)r=I(h)*r+X[i][k];
    r.c[0]=r.c[0]+I(-hp,hp)*I(mag(Y[i][P+1]));
    double e=0;for(int j=0;j<=G;j++){double m=.5*(r.c[j].l+r.c[j].h);e=up(e+max(up(r.c[j].h-m),up(m-r.c[j].l)));S.x[i].c[j]=I(m);}
    S.d[i]=up(up(sum[i]*ec)+e); if(!(S.d[i]<1))return false;}
  return true;}
static bool adv(St&S,double h,I sc,bool on,const TP&D,I s0,int dep=0){St o=S;if(step(S,h,sc,on,D,s0))return true;S=o;if(dep>10)return false;
  return adv(S,h/2,sc,on,D,s0,dep+1)&&adv(S,h/2,sc,on,D,s0+I(on?h/2:0),dep+1);} // s0,h dyadic
static bool run(const TP&D1,const TP&D2,I&e,double*dd=0){St S;for(int i=0;i<2;i++){double m=.5*(q.n0[i].l+q.n0[i].h);S.x[i]=cst(I(m));S.d[i]=up(q.n0[i].h-q.n0[i].l);}
  TP O; I w=Q(1,50),g=Q(49,50); if(mut==1)w=Q(1,40);
  for(int d=0;d<2;d++){for(int i=0;i<16;i++)if(!adv(S,1/16.,w,true,d?D2:D1,I(i/16.)))return false;
    if(d==0){for(int i=0;i<16;i++)if(!adv(S,1/16.,g,false,O,I(0)))return false;}
    else{for(int i=0;i<16;i++)if(!adv(S,1/16.,g,false,O,I(0)))return false;for(int i=0;i<8*(q.T-2);i++)if(!adv(S,1/8.,I(1),false,O,I(0)))return false;}}
  TP z=I(q.p[0])*S.x[0]+I(q.p[1])*S.x[1];double x=up(up(q.p[0]*S.d[0])+up(q.p[1]*S.d[1]));e=rng(z)+I(-x,x); if(dd){dd[0]=S.d[0];dd[1]=S.d[1];
   printf("  poly e:");for(int j=0;j<=4;j++)printf(" %.3e",z.c[j].l);printf(" err %.2e\n",x);}
  return true;}
static TP lin(double c,double w){TP r;r.c[0]=I(c);r.c[1]=I(w);return r;}
int main(int n,char**v){ if(n<16)return 1;double a[17];for(int i=1;i<n&&i<17;i++)a[i]=atof(v[i]);if(n>16)mut=(int)a[16];
  for(int i=0;i<2;i++){q.r[i]=Q(a[1+i],1e6);q.g[i]=Q(a[3+i],1e6);q.a[i]=Q(a[5+i],1e6);q.b[i]=Q(a[5+i],mut==2?6e6:3e6);q.n0[i]=Q(a[7+i],a[9]);q.p[i]=a[13+i];}
  q.T=(int)a[10];I bd=Q(a[15],1e7),e; TP D1=cst(Q(a[11],1000)),D2=cst(Q(a[12],1000));
  if(!(a[11]>0&&a[12]>0&&a[11]+a[12]<3000)){puts("REFUSED: point not interior");return 5;}
  if(!run(D1,D2,e)){puts("REFUSED: point run failed");return 2;} printf("point e in [%.12f,%.12f] bound %.7f\n",e.l,e.h,bd.l);
  if(!(e.h<bd.l)){puts("REFUSED: point not below bound");return 3;}
  long cells=0;double worst=1e9;for(int ed=0;ed<3;ed++){double mn=1e9;vector<pair<double,double>>st;for(int i=0;i<24;i++)st.push_back({(i+.5)/8,1/16.});
    while(!st.empty()){auto[c,w]=st.back();st.pop_back();cells++;TP z;bool ok= ed==0?run(z,lin(c,w),e):ed==1?run(lin(c,w),z,e):run(lin(c,w),lin(3-c,-w),e);
      if(ok&&e.l>bd.h){mn=min(mn,e.l);continue;} if(w<1e-4){printf("REFUSED: edge %d near %.5f value [%.8f,%.8f] ok=%d\n",ed,c,e.l,e.h,ok);return 4;}
      st.push_back({c-w/2,w/2});st.push_back({c+w/2,w/2});}
    printf("edge %d: e >= %.8f\n",ed,mn);worst=min(worst,mn);}
  printf("CERTIFIED cells %ld, edges >= %.8f > %.7f > point\n",cells,worst,bd.h);return 0;}
