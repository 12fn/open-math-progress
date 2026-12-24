// Exact (closed-form) dual solver at a fixed food level. Units: M=1, l_max=1. A=infinity or finite.
// x(a)=f-(f-xb)tau, tau=exp(-k a). s=x^3-V ; s'=(1+u)s-x^2 G, G=(1+3k)x+q-3kf-p x[x>=m].
#pragma once
#include <cmath>
#include <vector>
#include <algorithm>
#include <string>
#include <functional>
using namespace std;
struct Par{double k,phi,m,xb,A;};            // A<=0 : infinite
struct Sol{double H,R,E,Y;vector<double> sw;vector<int> u;};  // u[i] on piece i in increasing age; sw switch ages
inline void cub(double f,double d,double c3,double c2,double*g){ // c3 x^3+c2 x^2 , x=f-d t
  g[0]=c3*f*f*f+c2*f*f; g[1]=-3*c3*f*f*d-2*c2*f*d; g[2]=3*c3*f*d*d+c2*d*d; g[3]=-c3*d*d*d;}
inline double part(const double*g,double k,double u,double a){double s=0;for(int j=0;j<4;j++)s+=g[j]*exp(-j*k*a)/(1+u+j*k);return s;}
inline double integ(const double*g,double k,double c,double a,double b){ // int_a^b e^{-c(t-a)} poly(e^{-kt}) dt
  double s=0;for(int j=0;j<4;j++){double r=c+j*k;double e=exp(-j*k*a)*g[j]/r; s+= isinf(b)?e:e*(-expm1(-r*(b-a)));}return s;}
// evaluate value of newborn for prices p (births) and q (food)
inline Sol eval(const Par&P,double f,double p,double q){
  double k=P.k,d=f-P.xb,INFY=INFINITY,A=P.A>0?P.A:INFY;
  double am=P.m<=P.xb?0:(P.m>=f?INFY:log(d/(f-P.m))/k); if(am>A)am=A;
  auto age=[&](double x){return x<=P.xb?0.:(x>=f?INFY:log(d/(f-x))/k);};
  double gJ[4],gM[4]; cub(f,d,1+3*k,q-3*k*f,gJ); cub(f,d,1+3*k-p,q-3*k*f,gM);
  vector<double> nd={0,am,A};
  double a1=age((3*k*f-q)/(1+3*k)); if(a1>0&&a1<am)nd.push_back(a1);
  if(1+3*k-p!=0){double x=(3*k*f-q)/(1+3*k-p); if(x>P.m&&x<f){double a2=age(x); if(a2>am&&a2<A)nd.push_back(a2);}}
  sort(nd.begin(),nd.end()); nd.erase(unique(nd.begin(),nd.end()),nd.end());
  Sol r; vector<double> sw; vector<int> us; int u; double s=0;
  double aR=nd.back(); bool inf=isinf(aR); double GM=(1-p)*f+q; 
  if(inf){u=GM>0;} else {double x=f-d*exp(-k*aR); s=x*x*x; u=1;}
  us.push_back(u); vector<double> b={aR};
  for(int i=(int)nd.size()-2;i>=0;i--){double aL=nd[i]; const double*g=(aL>=am)?gM:gJ;
    auto val=[&](double a,double aa,double ss,double U){ // s at a<aa
      double c=isinf(aa)?0:(ss-part(g,k,U,aa)); return part(g,k,U,a)+(isinf(aa)?0:c*exp((1+U)*(a-aa)));};
    double sr=s; double ac=nd[i+1];
    if(!isinf(ac)&&sr==0){double mid=.5*(aL+ac),x=f-d*exp(-k*mid); double G=(1+3*k)*x+q-3*k*f-((aL>=am)?p*x:0); int nu=G>0; if(nu!=u){u=nu;b.push_back(ac);us.push_back(u);}}
    double sl=val(aL,ac,sr,u*P.phi);
    if((sl>0)!=(u==1)&&sl!=0){ // zero inside
      double lo=aL,hi=isinf(ac)?aL+1:ac; if(isinf(ac))while((val(hi,ac,sr,u*P.phi)>0)!=(u==1))hi=aL+2*(hi-aL);
      double flo=val(lo,ac,sr,u*P.phi),fhi=(isinf(ac)||hi<ac)?val(hi,ac,sr,u*P.phi):sr; int side=0; if(fhi==0)fhi=(u?1:-1)*1e-300;
      for(int t=0;t<120&&hi-lo>1e-15*(1+hi);t++){double c=(t<40)?(lo*fhi-hi*flo)/(fhi-flo):.5*(lo+hi); if(!(c>lo&&c<hi))c=.5*(lo+hi); double v=val(c,ac,sr,u*P.phi); if(v==0){lo=hi=c;break;}
        if((v>0)==(u==1)){hi=c;fhi=v;if(side==1)flo*=.5;side=1;}else{lo=c;flo=v;if(side==-1)fhi*=.5;side=-1;}}
      double z=.5*(lo+hi); b.push_back(z); u=!u; us.push_back(u); sl=val(aL,z,0,u*P.phi);}
    s=sl;}
  b.push_back(0); reverse(b.begin(),b.end()); reverse(us.begin(),us.end());
  // forward integrals
  double c3[4],c2[4]; cub(f,d,1,0,c3); cub(f,d,0,1,c2); double S=1; r.R=r.E=r.Y=0;
  for(size_t i=0;i<us.size();i++){double lo=b[i],hi=b[i+1],c=1+us[i]*P.phi; 
    r.E+=S*integ(c2,k,c,lo,hi); if(us[i])r.Y+=S*P.phi*integ(c3,k,c,lo,hi);
    if(hi>am){double l=max(lo,am); r.R+=S*exp(-c*(l-lo))*integ(c3,k,c,l,hi);} 
    if(!isinf(hi))S*=exp(-c*(hi-lo));}
  r.sw.assign(b.begin()+1,b.end()-1); r.u=us; r.H=P.xb*P.xb*P.xb-s; return r;}
// maximal yield per food q at (f, births coefficient rf). returns q; p,sol out. nan if infeasible
inline double fixedf(const Par&P,double f,double rf,double&p,Sol&S,double tol=1e-13){
  double B=1/rf;
  double q0=0; auto qp=[&](double p,Sol&S){ double q=q0; for(int i=0;i<200;i++){S=eval(P,f,p,q); double nq=q+(S.H-p*B)/S.E;
      bool done=!(fabs(nq-q)>tol*(1+fabs(nq))); q=nq; if(done)break;} q0=q; return q;};
  double lo=0,hi=1; Sol T; int c=0; double flo,fhi; qp(0,T); flo=T.R-B;
  if(flo<0){ qp(hi,T); while(T.R<B){lo=hi;flo=T.R-B;hi*=2; if(++c>60)return NAN; qp(hi,T);} fhi=T.R-B; }
  else { hi=0;fhi=flo;lo=-1; qp(lo,T); while(T.R>B){hi=lo;fhi=T.R-B;lo*=2; if(++c>60)return NAN; qp(lo,T);} flo=T.R-B; }
  int side=0;
  for(int i=0;i<150&&hi-lo>tol*(1+fabs(hi)+fabs(lo));i++){double mid=(i%8==7||fhi==flo)?.5*(lo+hi):(lo*fhi-hi*flo)/(fhi-flo); if(!(mid>lo&&mid<hi))mid=.5*(lo+hi); qp(mid,T); double v=T.R-B; if(fabs(v)<1e-15*B){lo=hi=mid;break;}
    if(v<0){lo=mid;flo=v;if(side==-1)fhi*=.5;side=-1;}else{hi=mid;fhi=v;if(side==1)flo*=.5;side=1;}}
  p=.5*(lo+hi); return qp(p,S);}
inline double yieldf(const Par&P,double r,double h,double f,double&p,double&q,Sol&S){ if(f*(1+h)>=1)return 0; q=fixedf(P,f,r*f,p,S); return isnan(q)?NAN:q*(1-h*f/(1-f))/f;}
inline string pat(const Sol&S){string s;for(int u:S.u)s+=u?'1':'0';return s;}
inline double len(const Par&P,double f,double a){return f-(f-P.xb)*exp(-P.k*a);}
inline double rho(const Par&P,double r,double f){ if(f<=P.m)return 0; double am=P.m<=P.xb?0:log((f-P.xb)/(f-P.m))/P.k; if(P.A>0&&am>=P.A)return 0; double c[4];cub(f,f-P.xb,1,0,c); return r*f*exp(-am)*integ(c,P.k,1,am,P.A>0?P.A:INFINITY);}
struct Best{double Y,f,p,q;Sol S;int nloc;};
inline Best best(const Par&P,double r,double h,int N=60){ Best B;B.Y=0;B.nloc=0; double f1=1/(1+h);
  if(rho(P,r,f1)<=1){return B;} double lo=P.m,hi=f1; for(int i=0;i<80;i++){double c=.5*(lo+hi); if(rho(P,r,c)>1)hi=c;else lo=c;} double f0=hi;
  vector<double> ys(N+1); double p,q;Sol S; auto F=[&](double f){double y=yieldf(P,r,h,f,p,q,S);return isnan(y)?0:y;};
  auto pt=[&](int i){double t=(double)i/N; return f0+(f1-f0)*t;};
  for(int i=0;i<=N;i++)ys[i]=(i==0||i==N)?0:F(pt(i));
  for(int i=1;i<N;i++)if(ys[i]>ys[i-1]&&ys[i]>=ys[i+1]){B.nloc++; double a=pt(i-1),b=pt(i+1);const double g=.6180339887498949; double c=b-g*(b-a),d=a+g*(b-a),yc=F(c),yd=F(d);
     for(int t=0;t<60&&b-a>1e-8;t++){if(yc>yd){b=d;d=c;yd=yc;c=b-g*(b-a);yc=F(c);}else{a=c;c=d;yc=yd;d=a+g*(b-a);yd=F(d);}}
     double f=.5*(a+b),y=F(f); if(y>B.Y){B.Y=y;B.f=f;B.p=p;B.q=q;B.S=S;}}
  return B;}
