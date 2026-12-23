// Independent simulation (RK4, scaled bounce steps). Folded M+, l>=0.
#include <stdio.h>
#include <math.h>
#include <stdlib.h>
typedef void(*F)(const double*,double*);
static void rk(F f,double*y,int n,double h){double a[8],b[8],c[8],d[8],u[8];f(y,a);for(int i=0;i<n;i++)u[i]=y[i]+h/2*a[i];f(u,b);for(int i=0;i<n;i++)u[i]=y[i]+h/2*b[i];f(u,c);for(int i=0;i<n;i++)u[i]=y[i]+h*c[i];f(u,d);for(int i=0;i<n;i++)y[i]+=h/6*(a[i]+2*b[i]+2*c[i]+d[i]);}
// shell: angles th,ph with momenta pth, L(=u[5]); energy^2=E2; coordinates (th,pth,ph,l,p,L)
static double E2=2;
static void sh(const double*u,double*d){double s=sin(u[0]),c=cos(u[0]),k=1+c*c,w=1-k*u[3],J2=u[1]*u[1]+u[5]*u[5]/(s*s);
 d[0]=u[1]/w/w; d[1]=u[5]*u[5]*c/(s*s*s)/w/w-J2*u[3]/(w*w*w)*(-2*s*c); d[2]=u[5]/(s*s)/w/w; d[3]=u[4]; d[4]=-J2*k/(w*w*w)-E2/pow(1+u[3],3); d[5]=0;}
static double EE=5013./4325;
static void di(const double*u,double*d){double X=u[0],Y=u[1],Z=u[2]+5,q=sqrt(X*X+Y*Y+Z*Z),m=6.5,f=m/2/q;
 // n^2=(1+f)^6/(1-f)^2*E^2-(1+f)^4
 double dn=(EE*(6*pow(1+f,5)/pow(1-f,2)+2*pow(1+f,6)/pow(1-f,3))-4*pow(1+f,3))*(-f/q);
 for(int i=0;i<3;i++)d[i]=u[3+i];double g=dn/2/q;d[3]=g*X;d[4]=g*Y;d[5]=g*Z;}
static double n2(double q){double f=3.25/q;return pow(1+f,6)/pow(1-f,2)*EE-pow(1+f,4);}
int main(){
 for(double e=.2;e>.04;e/=2){double i0=M_PI/4,jj=E2-1-e*e,u[6]={M_PI/2,-sqrt(jj)*sin(i0),0,0,e,sqrt(jj)*cos(i0)};
  double T=2/(e*e/2),t=0;while(t<T){double dd[6];sh(u,dd);double h=2*u[4]/-dd[4]/24;double p[6];
   for(;;){for(int i=0;i<6;i++)p[i]=u[i];rk(sh,u,6,h);t+=h;if(u[3]<0)break;if(t>T)break;}
   if(u[3]<0){for(int k=0;k<6;k++){double g=-u[3]/u[4];rk(sh,u,6,g);t+=g;}u[3]=0;u[4]=fabs(u[4]);}}
  // J vector: node longitude
  double s=sin(u[0]),c=cos(u[0]),cp=cos(u[2]),sp=sin(u[2]),pt=u[1],pf=u[5]/s; // J=n x p, p=pt e_th+pf e_ph
  double Jx=-pt*sp-pf*c*cp,Jy=pt*cp-pf*c*sp; printf("shell eps=%.3f node=%.5f\n",e,atan2(Jx,-Jy));}
 // averaged prediction
 double pr=0;{int N=20000;double ci=cos(M_PI/4),h=1e-4;for(int j=0;j<N;j++){double s=2*M_PI*j/N;pr+=(pow(3+(1-(ci+h)*(ci+h))*sin(s)*sin(s),2./3)-pow(3+(1-(ci-h)*(ci-h))*sin(s)*sin(s),2./3))/(2*h)/N;}printf("averaged prediction %.5f\n",2*pr/pow(3,2./3));}
 for(int k=0;k<3;k++){double e[3]={.3,.1,.02};double vr=.2,q=13,v=sqrt(n2(q)-vr*vr-e[k]*e[k]);double u[6]={12,0,0,vr,v,e[k]};double t=0;long nb=0;double tl=0;
  while(t<1e9){double dd[6];di(u,dd);double qq=sqrt(u[0]*u[0]+u[1]*u[1]+(u[2]+5)*(u[2]+5));double h=.01*qq;if(u[2]==0){double hh=2*u[5]/-dd[5]/30;if(hh<h)h=hh;}
   rk(di,u,6,h);t+=h;if(u[2]<0){for(int j=0;j<6;j++){double g=-u[2]/u[5];rk(di,u,6,g);t+=g;}u[2]=0;u[5]=fabs(u[5]);nb++;tl=t;}
   else if(u[2]>0&&u[2]<1e-1&&0)break;}
  printf("disk w0=%.2f bounces=%ld last bounce s=%.3e, at s=%.1e: r=%.3e z=%.3e w=%.3e\n",e[k],nb,tl,t,hypot(u[0],u[1]),u[2],u[5]);}
}
