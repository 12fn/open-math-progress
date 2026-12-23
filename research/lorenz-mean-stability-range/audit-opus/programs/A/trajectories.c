#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <omp.h>
static double S,B;
#pragma omp threadprivate(S,B)
static inline void f(double q,const double*u,double*d){double X=u[0],Y=u[1],Z=u[2];
 d[0]=S*(Y-X);d[1]=(q+1)*X-Y-q*X*Z;d[2]=B*(X*Y-Z);
 d[3]=S*(u[4]-u[3]);d[4]=(q+1-q*Z)*u[3]-u[4]-q*X*u[5];d[5]=B*(Y*u[3]+X*u[4]-u[5]);
 double x2=X*X; d[6]=1-Z;d[7]=(1-Z)*(1-Z);d[8]=x2*Z;d[9]=Y*Y;d[10]=x2*x2;d[11]=Y*Y*Z;d[12]=Z*Z*Z;d[13]=x2*Z*Z;d[14]=x2*Y*Y;}

#define N 15
static void step(double q,double h,double*u){double a[N],b[N],c[N],d[N],w[N];int i;f(q,u,a);for(i=0;i<N;i++)w[i]=u[i]+h/2*a[i];f(q,w,b);for(i=0;i<N;i++)w[i]=u[i]+h/2*b[i];f(q,w,c);for(i=0;i<N;i++)w[i]=u[i]+h*c[i];f(q,w,d);for(i=0;i<N;i++)u[i]+=h/6*(a[i]+2*b[i]+2*c[i]+d[i]);}
int main(int argc,char**argv){ long maxs=atol(argv[1]);
 double bs[]={0.01,0.03,0.1,0.3,1,2,8./3,5,12,40}; double fr[]={-0.5,0.02,0.1,0.25,0.4,0.55,0.7,0.8,0.9,0.96,0.99,0.999,1}; double rs[]={2,5,10,15,20,28,40,60,100,200,400,1e3,3e3,1e4,1e5,1e6};
 int nb=10,nf=13,nr=16,nic=4;
 #pragma omp parallel for collapse(4) schedule(dynamic) num_threads(16)
 for(int ib=0;ib<nb;ib++)for(int jf=0;jf<nf;jf++)for(int ir=0;ir<nr;ir++)for(int ic=0;ic<nic;ic++){
  B=bs[ib];double lo=(2*B+1)/3;S=lo+fr[jf]*(B+1-lo);double q=rs[ir]-1;
  unsigned sd=ib*7919+jf*131+ir*17+ic+1; double u[N]={0};
  double A=2*sqrt(S/B)*ic; 
  u[0]=ic==0?1e-3:0.3*A; u[1]=ic==0?1e-3:0.5*A; u[2]=ic==0?0:(ic==1?1.0:0.6*ic); (void)sd;
  if(ic==0){u[0]=1e-3;u[1]=1e-3;u[2]=0;}
  double h=0.02/sqrt((q+1)*fmax(fmax(S,B),1)*(1+0.3*sqrt(S))+S*S+B*B+1);
  double m=fmin(fmin(B,1),S); double Tt=40/m, T=300/m; long nt=Tt/h,nn=T/h; if(nt>maxs)nt=maxs; if(nn>2*maxs)nn=2*maxs;
  u[3]=1;u[4]=.3;u[5]=.2;double lg=0;int conv=0;
  for(long n=0;n<nt+nn;n++){ if(n==nt){for(int i=6;i<N;i++)u[i]=0;lg=0;}
   step(q,h,u);
   if((n&63)==0){double g=sqrt(u[3]*u[3]+u[4]*u[4]+u[5]*u[5]);lg+=log(g);u[3]/=g;u[4]/=g;u[5]/=g;
     if(fabs(fabs(u[0])-1)<1e-5&&fabs(fabs(u[1])-1)<1e-5&&fabs(u[2]-1)<1e-5){conv=1;break;}}}
  double t=nn*h;
  #pragma omp critical
  {printf("%g %g %g %g %d %d %.6g",B,fr[jf],S,q+1,ic,conv,conv?0:lg/t); for(int i=6;i<N;i++)printf(" %.8g",conv?0:u[i]/t);printf(" %.4g\n",t);}
 }}
