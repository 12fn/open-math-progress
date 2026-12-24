// Independent time simulation of the whole population from the definition: cohorts carry (length, number); food z(t) is dynamic.
//   l' = k (f-l),  n' = -(1+F(l)) n,  births = r f sum_{l>=m} l^3 n,  z' = nu (1-z) - f sum l^2 n,  f=z/(z+h).
// Fishing depends on LENGTH only, on given length bands. Prints the long-run yield (per nu). usage: simulate want tol k phi m xb A r h nu T dt z0 n0 lo1 hi1 [lo2 hi2 ...]
// Ends with exit code 1 unless the yield is within tol of want and steady to within tol over the last 20 time units.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <deque>
#include <vector>
#include <cassert>
#ifdef NDEBUG
#error assertions required
#endif
using namespace std;
int main(int c,char**v){if(c<17){fputs("usage: see the head of simulate.cpp\n",stderr);return 64;} double want=atof(v[1]),tol=atof(v[2]); c-=2;v+=2; assert(c>=15&&(c-13)%2==0); double k=atof(v[1]),phi=atof(v[2]),m=atof(v[3]),xb=atof(v[4]),A=atof(v[5]),r=atof(v[6]),h=atof(v[7]),nu=atof(v[8]),T=atof(v[9]),dt=atof(v[10]),z=atof(v[11]),n0=atof(v[12]);
  vector<pair<double,double>> band; for(int i=13;i+1<c;i+=2)band.push_back({atof(v[i]),atof(v[i+1])});
  struct C{double l,n;}; deque<C> P; int cap=(int)llround(A/dt); for(int i=0;i<cap;i++){double a=(i+.5)*dt; P.push_back({.5*(1-exp(-k*a))+xb*exp(-k*a),n0*exp(-2*a)*dt});}
  long steps=llround(T/dt); double ys=0,yt=0; int w=0; double ymin=1e9,ymax=-1e9,zs=0;
  for(long s=0;s<steps;s++){ // midpoint rule in food; growth exact within the step; fraction of the step spent in each band
    auto rates=[&](double f,double&E,double&B){E=B=0;for(auto&q:P){double l2=q.l*q.l;E+=l2*q.n;if(q.l>=m)B+=l2*q.l*q.n;}};
    double E,B;double f=z/(z+h);rates(f,E,B); double zm=z+.5*dt*(nu*(1-z)-f*E); if(zm<0)zm=0; double fm=zm/(zm+h),e=exp(-k*dt); double Y=0,E2=0,B2=0;
    for(auto&q:P){ double l1=fm-(fm-q.l)*e, n1=q.n, lm=.5*(q.l+l1),t=0; double a=min(q.l,l1),b=max(q.l,l1);
      for(auto&d:band){double o=min(b,d.second)-max(a,d.first); if(b>a){if(o>0)t+=o/(b-a);}else if(q.l>=d.first&&q.l<d.second)t=1;}
      double Z=1+phi*t,surv=exp(-Z*dt),mean=n1*(1-surv)/(Z*dt); Y+=phi*t*mean*lm*lm*lm*dt; E2+=lm*lm*mean; double am=b>a?(b<=m?0:a>=m?1:(b-m)/(b-a)):(b>=m); B2+=am*lm*lm*lm*mean; q.l=l1;q.n=n1*surv;}
    z+=dt*(nu*(1-zm)-fm*E2); if(z<1e-9)z=1e-9; double b=r*fm*B2*dt; P.push_front({xb*exp(-k*dt*.5)+fm*(1-exp(-k*dt*.5)),b*exp(-.5*dt)}); P.pop_back();
    ys+=Y;w++; if((s+1)%llround(1/dt)==0){double y=ys/(w*dt)/nu; double tt=(s+1)*dt; if(tt>T-20){yt+=y;zs+=z;ymin=min(ymin,y);ymax=max(ymax,y);} ys=0;w=0;} }
  printf("dt=%g long-run yield %.6f (range over last 20 time units %.6f..%.6f) mean z %.5f\n",dt,yt/20,ymin,ymax,zs/20);
  bool ok=fabs(yt/20-want)<=tol&&ymax-ymin<=tol; printf("%s: wanted %.7f within %g\n",ok?"agrees":"DOES NOT AGREE",want,tol); return !ok;}
