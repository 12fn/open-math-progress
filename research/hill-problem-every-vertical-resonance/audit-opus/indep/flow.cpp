// Independent KS-regularised Hill flow in IEEE quad (aarch64 long double). Taylor method.
// y=(ar,ai,br,bi,vr,vi,cr,ci), t. K=|w|^2/2-1+g r/2+r^3/2-3 r x^2/2-r l
#include <cmath>
#include <cstring>
typedef long double R;
const int N=34;
struct S{R c[N+1];};
static inline R conv(const R*a,const R*b,int n){R s=0;for(int i=0;i<=n;i++)s+=a[i]*b[n-i];return s;}
static void taylor(const R*y0,R g,R c[9][N+1]){
  static thread_local R r[N+1],x[N+1],l[N+1],r2[N+1],x2[N+1],SS[N+1],rx[N+1];
  for(int i=0;i<9;i++)c[i][0]=y0[i];
  R *ar=c[0],*ai=c[1],*br=c[2],*bi=c[3],*vr=c[4],*vi=c[5],*cr=c[6],*ci=c[7];
  for(int n=0;n<N;n++){
    r[n]=conv(ar,ar,n)+conv(ai,ai,n)+conv(br,br,n)+conv(bi,bi,n);
    x[n]=2*(conv(ar,br,n)+conv(ai,bi,n));
    l[n]=conv(br,ci,n)-conv(bi,cr,n)-conv(ar,vi,n)+conv(ai,vr,n);
    r2[n]=conv(r,r,n);x2[n]=conv(x,x,n);rx[n]=conv(r,x,n);
    SS[n]=(n==0?g/2:0)+1.5L*r2[n]-1.5L*x2[n]-l[n];
    R d[9];
    d[0]=vr[n]-conv(r,ai,n); d[1]=vi[n]+conv(r,ar,n);
    d[2]=cr[n]+conv(r,bi,n); d[3]=ci[n]-conv(r,br,n);
    // w' = -dK/du = -(2 S u - 3 r x dx/du - r dl/du)
    d[4]=-2*conv(SS,ar,n)+6*conv(rx,br,n)-conv(r,vi,n);
    d[5]=-2*conv(SS,ai,n)+6*conv(rx,bi,n)+conv(r,vr,n);
    d[6]=-2*conv(SS,br,n)+6*conv(rx,ar,n)+conv(r,ci,n);
    d[7]=-2*conv(SS,bi,n)+6*conv(rx,ai,n)-conv(r,cr,n);
    d[8]=2*r[n];
    for(int i=0;i<9;i++)c[i][n+1]=d[i]/(n+1);
  }
}
static void ev(R c[9][N+1],R h,R*y){for(int i=0;i<9;i++){R s=c[i][N];for(int k=N-1;k>=0;k--)s=s*h+c[i][k];y[i]=s;}}
static R G(const R*y){return y[0]*y[4]+y[1]*y[5];}
extern "C" int passages(const R*u0,const R*gp,int np,R*out,int skipfirst){
  // records np successive zeros of Re(conj(a) v), starting on one
  R y[9],z[9];memcpy(y,u0,9*sizeof(R));R g=*gp;static thread_local R c[9][N+1];
  int k=0;bool started=false;R H=0.10L/(1+fabsl(y[0])*0.5L);
  R prev=0;
  for(int it=0;it<200000&&k<np;it++){
    taylor(y,g,c);
    // step from last coeffs
    R m=0;for(int i=0;i<8;i++)m=fmaxl(m,fabsl(c[i][N]));
    R h=powl(1e-35L/(m+1e-300L),1.0L/N);if(h>0.3L)h=0.3L;
    ev(c,h,z);R a=started?G(y):0,b=G(z);
    if(started&&((a>0)!=(b>0))){
      // root in (0,h)
      R lo=0,hi=h;for(int j=0;j<12;j++){R q=(lo+hi)/2;ev(c,q,z);if((G(z)>0)==(a>0))lo=q;else hi=q;}
      R q=(lo+hi)/2;
      for(int j=0;j<8;j++){ // secant/Newton with exact derivative via small taylor
        ev(c,q,z);R f=G(z);
        R d[9];for(int i=0;i<8;i++){R s=N*c[i][N];for(int k2=N-1;k2>=1;k2--)s=s*q+k2*c[i][k2];d[i]=s;}
        R fp=d[0]*z[4]+d[1]*z[5]+z[0]*d[4]+z[1]*d[5];R dq=f/fp;q-=dq;if(fabsl(dq)<1e-34L)break;}
      ev(c,q,z);memcpy(out+9*k,z,9*sizeof(R));k++;
      memcpy(y,z,9*sizeof(R));started=false;continue;
    }
    memcpy(y,z,9*sizeof(R));started=true;
  }
  return k;
}
extern "C" int flowfix(const R*u0,const R*gp,const R*send,int nout,R*out){
  // dense output at nout equal s-steps
  R y[9],z[9];memcpy(y,u0,9*sizeof(R));static thread_local R c[9][N+1];R ds=*send/nout;
  for(int k=0;k<nout;k++){R left=ds;while(left>0){taylor(y,*gp,c);R m=0;for(int i=0;i<8;i++)m=fmaxl(m,fabsl(c[i][N]));
    R h=powl(1e-35L/(m+1e-300L),1.0L/N);if(h>0.3L)h=0.3L;if(h>=left){h=left;left=0;}else left-=h;ev(c,h,z);memcpy(y,z,9*sizeof(R));}
    memcpy(out+9*k,y,9*sizeof(R));}
  return 0;}
