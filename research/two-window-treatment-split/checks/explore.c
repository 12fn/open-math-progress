/* Exploratory random search, floating point only (RK4). Evidence for CONJECTURES.md, not proof.
   cc -O2 -o explore explore.c -lm ; ./explore MODE SAMPLES SEED
   MODE: table  two windows, Dtot=Dmax=3, coefficients sampled from Table 1 of the paper,
                beta=alpha/3, nmax=1, steady-state start, p=(1,1), T one day after the last midpoint
         wide   same, but alpha up to 10
         stem   same as table with p=(0,1); looks for minimizers with unused budget
   Window length is random in [0.01,0.5]. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
static double r[2],al[2],be[2],g[2],p[2],w,T,n0[2]; static int M=12;
static void leg(double*n,double a,double len){
  double h=len/M;
  for(int k=0;k<M;k++){ double q[4][2],v[2];
    for(int s=0;s<4;s++){ double c=s==0?0:s==3?1:.5,t=(k+c)*h;
      for(int i=0;i<2;i++) v[i]=n[i]+(s?c*h*q[s-1][i]:0);
      double room=1-v[0]-v[1],x=g[0]*v[0]-g[1]*v[1];
      for(int i=0;i<2;i++) q[s][i]=v[i]*(r[i]*room-al[i]*a-2*be[i]*a*a*t)+(i?x:-x);}
    for(int i=0;i<2;i++) n[i]+=h*(q[0][i]+2*q[1][i]+2*q[2][i]+q[3][i])/6;}
}
static double e(double x,double y){ double n[2]={n0[0],n0[1]};
  leg(n,x/w,w);leg(n,0,1-w);leg(n,y/w,w);leg(n,0,T-1-w); return p[0]*n[0]+p[1]*n[1];}
static double U(double a,double b){return a+(b-a)*drand48();}
int main(int c,char**v){ const char*m=v[1]; long N=atol(v[2]); srand48(atol(v[3]));
  int stem=!strcmp(m,"stem"); double top=strcmp(m,"wide")?0:log(10.),D=3; long hit=0,slack=0,crit=0; double best=0;
  for(long t=0;t<N;t++){
    for(int i=0;i<2;i++){r[i]=U(.0347,.3466);g[i]=U(0,.3);al[i]=exp(U(-10,top));be[i]=al[i]/3;}
    if(stem&&al[1]>al[0]){double z=al[0];al[0]=al[1];al[1]=z;be[0]=al[0]/3;be[1]=al[1]/3;}
    n0[0]=g[1]/(g[0]+g[1]);n0[1]=1-n0[0];p[0]=!stem;p[1]=1;w=U(.01,.5);T=2;M=12;
    if(!stem){ double E0=e(0,D),E1=e(D,0),b=9,bx=0;
      for(int k=1;k<20;k++){double q=e(D*k/20,D-D*k/20);if(q<b){b=q;bx=D*k/20;}}
      double lo=fmin(E0,E1),gain=(lo-b)/lo;
      if(gain>1e-7){M=100;E0=e(0,D);E1=e(D,0);b=e(bx,D-bx);lo=fmin(E0,E1);gain=(lo-b)/lo;}
      if(gain>1e-7){hit++;if(gain>best){best=gain;printf("gain %.3e x=%.2f e=(%.8f %.8f %.8f) r=%.4f,%.4f g=%.4f,%.4f al=%.5f,%.5f w=%.3f\n",gain,bx,E0,b,E1,r[0],r[1],g[0],g[1],al[0],al[1],w);}}
    } else { double b=9,bx=0,by=0;
      for(int i=0;i<=12;i++)for(int j=0;i+j<=12;j++){double q=e(D*i/12,D*j/12);if(q<b){b=q;bx=i;by=j;}}
      if(bx+by<12){slack++;
        if(bx>0&&by>0){crit++;if(crit<=8)printf("slack interior at (%g,%g)/12 of Dmax e=%.8f r=%.4f,%.4f g=%.4f,%.4f al=%.5f,%.5f w=%.3f\n",bx,by,b,r[0],r[1],g[0],g[1],al[0],al[1],w);}
        else if(bx+by>0&&best++<4)printf("slack one-window at (%g,%g)/12 e=%.8f r=%.4f,%.4f g=%.4f,%.4f al=%.5f,%.5f w=%.3f\n",bx,by,b,r[0],r[1],g[0],g[1],al[0],al[1],w);}
    }}
  if(stem)printf("%s: %ld samples, unused budget at grid minimum in %ld, of which both windows positive %ld\n",m,N,slack,crit);
  else printf("%s: %ld samples, strict interior split in %ld\n",m,N,hit);
}
