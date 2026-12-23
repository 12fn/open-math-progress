// several fares: D_n=V_n-V_{n-1}, RK4 long double, thresholds by cubic Hermite root
#include <cstdio>
#include <cmath>
#include <vector>
#include <cstdlib>
using namespace std; typedef long double R; typedef vector<R> Ve;
int main(int c,char**v){int k=atoi(v[1]),N=atoi(v[2]);R h=atof(v[3]);Ve l(k),p(k);for(int i=0;i<k;i++){l[i]=atof(v[4+i]);p[i]=atof(v[4+k+i]);}
 auto g=[&](R D){R s=0;for(int i=0;i<k;i++)if(p[i]>D)s+=l[i]*(p[i]-D);return s;};
 auto f=[&](const Ve&D,Ve&o){R pr=0;for(int n=1;n<=N;n++){R z=g(D[n]);o[n]=z-pr;pr=z;}};
 Ve D(N+1),k1(N+1),k2(N+1),k3(N+1),k4(N+1),w(N+1),E(N+1),kn(N+1);vector<Ve> T(k,Ve(N+1,-1));
 R t=0;f(D,k1);while(T[1][N]<0){for(int n=1;n<=N;n++)w[n]=D[n]+h/2*k1[n];f(w,k2);for(int n=1;n<=N;n++)w[n]=D[n]+h/2*k2[n];f(w,k3);for(int n=1;n<=N;n++)w[n]=D[n]+h*k3[n];f(w,k4);
  for(int n=1;n<=N;n++)E[n]=D[n]+h/6*(k1[n]+2*k2[n]+2*k3[n]+k4[n]);f(E,kn);
  for(int j=1;j<k;j++)for(int n=1;n<=N;n++)if(D[n]<=p[j]&&E[n]>p[j]){R A=0,B=1;for(int i=0;i<70;i++){R s=(A+B)/2,s2=s*s,s3=s2*s;R q=(2*s3-3*s2+1)*D[n]+(s3-2*s2+s)*h*k1[n]+(-2*s3+3*s2)*E[n]+(s3-s2)*h*kn[n];(q<=p[j]?A:B)=s;}T[j][n]=t+A*h;}
  D=E;k1=kn;t+=h;
  if(k==2){static int nx=250; if(nx+12*sqrtl(nx)+50<N&&T[1][nx]>=0){R L=l[0]+l[1],a=l[1]/logl(L/l[0]),x=l[0]/a,y=L/a,qp=0,qm=0;for(int n=0;n<=N;n++){R u=n?p[1]-D[n]:p[1]-p[0];R z=n-a*t;if(u>0)qp+=z*u*expl(-n*logl(y)+(y-1)*a*t);else qm+=z*u*expl(-n*logl(x)-(1-x)*a*t);}
   printf("  m %d T-dn %.7Lf moments-x %.7Lf\n",nx,T[1][nx]-nx/a,logl(l[1]*L*qp/(2*a*(L-a)*qm))/l[1]);fflush(stdout);nx*=2;}}
 }
 R Lp=l[0];for(int j=1;j<k;j++){R d=logl((Lp+l[j])/Lp)/l[j];Lp+=l[j];printf("fare %d delta %.8Lf\n",j+1,d);for(int n:{1,5,25,50,100,150,200,250,300,500,1000,1500,2000,4000})if(n<=N)printf("   n %d T-dn %.6Lf n^2(w-d) %.4Lf\n",n,T[j][n]-d*n,n*(R)n*(T[j][n]-(n>1?T[j][n-1]:0)-d));}
}
