/* Exploratory only, floating point. The paper's own schedule: N=30, Dmax=3, Dtot=60, nmax=1,
   steady-state start, midpoints at day i-1/2, T=31, beta=alpha/3, p=(1,1).
   Projected gradient (central differences) from many starts, then a pairwise-exchange search over
   0/3 schedules. Reports the best mixed schedule against the best 0/3 schedule found.
   cc -O2 -o explore30 explore30.c -lm ; ./explore30 r1 r2 g1 g2 al1 al2 window STARTS
   or ./explore30 random SAMPLES SEED STARTS */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#define N 30
static double r[2],al[2],be[2],g[2],w,n0[2]; static const double DM=3,DT=60,T=31;
static void leg(double*n,double a,double len,int M){
  double h=len/M;
  for(int k=0;k<M;k++){ double q[4][2],v[2];
    for(int s=0;s<4;s++){ double c=s==0?0:s==3?1:.5,t=(k+c)*h;
      for(int i=0;i<2;i++) v[i]=n[i]+(s?c*h*q[s-1][i]:0);
      double room=1-v[0]-v[1],x=g[0]*v[0]-g[1]*v[1];
      for(int i=0;i<2;i++) q[s][i]=v[i]*(r[i]*room-al[i]*a-2*be[i]*a*a*t)+(i?x:-x);}
    for(int i=0;i<2;i++) n[i]+=h*(q[0][i]+2*q[1][i]+2*q[2][i]+q[3][i])/6;}
}
static double from(const double*n,const double*d,int i){ double m[2]={n[0],n[1]};
  for(;i<N;i++){leg(m,d[i]/w,w,10);leg(m,0,i<N-1?1-w:T-(N-.5)-w/2,5);} return m[0]+m[1];}
static double grad(const double*d,double*G){ double n[2]={n0[0],n0[1]},q[N],h=1e-4; memcpy(q,d,sizeof q);
  double E=from(n,d,0);
  for(int i=0;i<N;i++){q[i]=d[i]+h;double a=from(n,q,i);q[i]=d[i]-h;G[i]=(a-from(n,q,i))/(2*h);q[i]=d[i];
    leg(n,d[i]/w,w,10);leg(n,0,1-w,5);} return E;}
static void proj(double*d){double hi=DM;for(int i=0;i<N;i++)hi=fmax(hi,fabs(d[i])+DM);double lo=-hi;for(int k=0;k<200;k++){double m=(lo+hi)/2,s=0;
  for(int i=0;i<N;i++)s+=fmin(DM,fmax(0,d[i]+m)); if(s>DT)hi=m;else lo=m;}
  for(int i=0;i<N;i++)d[i]=fmin(DM,fmax(0,d[i]+lo));double s=0;for(int i=0;i<N;i++)s+=d[i];
  if(fabs(s-DT)>1e-3)for(int i=0;i<N;i++)d[i]=DT/N; /* rounding failed: harmless feasible restart */ }
static double val(const double*d){return from(n0,d,0);}
static double descend(double*d){ double G[N],t[N],E=grad(d,G),st=1/fabs(E);
  for(int k=0;k<1500;k++){ int ok=0; for(;st*fabs(E)>1e-7;st/=2){for(int i=0;i<N;i++)t[i]=d[i]-st*G[i];proj(t);double F=val(t);if(F<E*(1-1e-13)){ok=1;break;}}
    if(!ok)break; memcpy(d,t,sizeof t);E=grad(d,G);st*=3;} return E;}
static double swaps(double*d){double E=val(d);for(int go=1;go;){go=0;for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(d[i]>1.5&&d[j]<1.5){d[i]=0;d[j]=3;double F=val(d);if(F<E*(1-1e-13)){E=F;go=1;break;}d[i]=3;d[j]=0;}}return E;}
static void one(int starts,int verbose,int*split,double*gain){ double B=9,V=9,bd[N],vd[N],d[N];
  n0[0]=g[1]/(g[0]+g[1]);n0[1]=1-n0[0];be[0]=al[0]/3;be[1]=al[1]/3;
  for(int s=0;s<starts;s++){ int c=0;
    for(int i=0;i<N;i++)d[i]=s==0?2:s==1?(i>=10)*3.:3*drand48(); proj(d);
    double E=descend(d); if(E<B){B=E;memcpy(bd,d,sizeof d);}
    if(s==1){for(int i=0;i<N;i++)d[i]=(i>=10)*3.;} else { /* round to the 20 largest */
      int o[N];for(int i=0;i<N;i++)o[i]=i;for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)if(d[o[j]]>d[o[i]]){int z=o[i];o[i]=o[j];o[j]=z;}
      for(c=0;c<N;c++)d[o[c]]=c<20?3:0;}
    E=swaps(d); if(E<V){V=E;memcpy(vd,d,sizeof d);} }
  memcpy(d,vd,sizeof d);double E=descend(d);if(E<B){B=E;memcpy(bd,d,sizeof d);}
  int in=0;for(int i=0;i<N;i++)in+=bd[i]>.01&&bd[i]<2.99; *gain=(V-B)/V;*split=in;
  if(verbose){double G[N];printf("best mixed %.10g, best 0/3 found %.10g, relative gain %.3e, fractional entries %d\n mixed:",B,V,*gain,in);
    for(int i=0;i<N;i++)printf(" %.3f",bd[i]);grad(bd,G);printf("\n de/dD / e:");for(int i=0;i<N;i++)printf(" %.4f",G[i]/B);printf("\n 0/3:");for(int i=0;i<N;i++)printf(" %d",(int)vd[i]);puts("");}}
int main(int c,char**v){int s;double G; srand48(1);
  if(!strcmp(v[1],"random")){long n=atol(v[2]),h=0,h4=0;double mx=0;srand48(atol(v[3]));w=.02;
    for(long t=0;t<n;t++){for(int i=0;i<2;i++){r[i]=.0347+drand48()*.3119;g[i]=.3*drand48();al[i]=exp(-10*drand48());}
      one(atoi(v[4]),0,&s,&G); if(s&&G>1e-6)h++; if(s&&G>1e-3)h4++; if(G>mx){mx=G;printf("gain %.3e fractional %d r=%.4f,%.4f g=%.4f,%.4f al=%.5f,%.5f\n",G,s,r[0],r[1],g[0],g[1],al[0],al[1]);fflush(stdout);}}
    printf("%ld samples, mixed beats every 0/3 schedule found by >1e-6 relative in %ld, >1e-3 in %ld\n",n,h,h4);}
  else {r[0]=atof(v[1]);r[1]=atof(v[2]);g[0]=atof(v[3]);g[1]=atof(v[4]);al[0]=atof(v[5]);al[1]=atof(v[6]);w=atof(v[7]);one(atoi(v[8]),1,&s,&G);}
}
