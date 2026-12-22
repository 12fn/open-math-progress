#include <stdio.h>
#include <math.h>
static double r[2]={.04,.34},g[2]={.001,.1},al[2]={.003,.05},be[2]={.11,.0003},w=.02;
static void F(double a,double s,const double*n,double*d){double R=1-n[0]-n[1],x=g[0]*n[0]-g[1]*n[1];
 d[0]=n[0]*(r[0]*R-al[0]*a-2*be[0]*a*a*s)-x;d[1]=n[1]*(r[1]*R-al[1]*a-2*be[1]*a*a*s)+x;}
static void leg(double*n,double a,double L,int M){double h=L/M,k1[2],k2[2],k3[2],k4[2],v[2];
 for(int q=0;q<M;q++){double s=q*h;F(a,s,n,k1);for(int i=0;i<2;i++)v[i]=n[i]+h/2*k1[i];F(a,s+h/2,v,k2);for(int i=0;i<2;i++)v[i]=n[i]+h/2*k2[i];F(a,s+h/2,v,k3);for(int i=0;i<2;i++)v[i]=n[i]+h*k3[i];F(a,s+h,v,k4);
 for(int i=0;i<2;i++)n[i]+=h/6*(k1[i]+2*k2[i]+2*k3[i]+k4[i]);}}
static double e(double x,double y){double n[2]={100./101,1./101};leg(n,x/w,w,40);leg(n,0,1-w,40);leg(n,y/w,w,40);leg(n,0,1-w,40);return n[1];}
int main(){int N=600;double b=9,B=9,bx=0,by=0,Bx=0,By=0;for(int i=0;i<=N;i++)for(int j=0;i+j<=N;j++){double x=3.*i/N,y=3.*j/N,v=e(x,y);if(v<b){b=v;bx=x;by=y;}if((!i||!j||i+j==N)&&v<B){B=v;Bx=x;By=y;}}
 printf("grid min %.10f at %.4f %.4f; boundary min %.10f at %.4f %.4f\n",b,bx,by,B,Bx,By);
 double h=1e-4,x=.4994536,y=1.1538933;printf("central gradient %.2e %.2e\n",(e(x+h,y)-e(x-h,y))/2/h,(e(x,y+h)-e(x,y-h))/2/h);}
