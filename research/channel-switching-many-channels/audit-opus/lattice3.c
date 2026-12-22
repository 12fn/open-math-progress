/* Referee's own program. n=3 (or n=2 with -2) partly observed channels, decisions on a time lattice h.
   UNRESTRICTED: may leave good, may choose any hidden channel, any number of changes per epoch.
   Hidden channel code: type*N+age, belief exact at lattice times (last age absorbing).
   Discount beta=exp(-lam*h); lam=0 gives relative value iteration.
   usage: lattice3 a c delta(h/a) U(max age/a) lam n */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <omp.h>
int main(int k,char**v){double a=atof(v[1]),c=atof(v[2]),de=atof(v[3]),U=atof(v[4]),lam=atof(v[5]);int n=atoi(v[6]);
 double b=1-a,h=a*de;int N=(int)(U/de)+1,K=2*N;double e=exp(-de),be=exp(-lam*h);
 double*p=malloc(K*8);int*nx=malloc(K*sizeof(int));
 for(int i=0;i<N;i++){double q=exp(-de*i);p[i]=a*(1-q);p[N+i]=a+b*q;nx[i]=i<N-1?i+1:i;nx[N+i]=N+(i<N-1?i+1:i);}
 double P1[2]={a*(1-e),a+b*e};
 /* int_0^h e^{-lam s}F_s(x) ds */
 double A0=lam>0?(1-be)/lam:h,A1=(1-exp(-(1/a+lam)*h))/(1/a+lam);double r[2]={a*(A0-A1),a*A0+b*A1};
 int J=n==3?K:1;size_t Z=(size_t)K*J;
 double*V[2],*W[2],*X[2];for(int x=0;x<2;x++){V[x]=calloc(Z,8);W[x]=calloc(Z,8);X[x]=calloc(Z,8);}
#define I(i,j) ((size_t)(i)*J+(j))
 double g=0;int it;double lo=0,hi=0;int maxr=0;
 for(it=0;it<400000;it++){
  #pragma omp parallel for
  for(int i=0;i<K;i++)for(int j=0;j<J;j++){size_t s=I(nx[i],n==3?nx[j]:0);for(int x=0;x<2;x++)W[x][I(i,j)]=X[x][I(i,j)]=r[x]+be*((1-P1[x])*V[0][s]+P1[x]*V[1][s]);}
  int rr=0;double ch;do{ch=0;
   #pragma omp parallel for reduction(max:ch)
   for(int i=0;i<K;i++)for(int j=0;j<J;j++)for(int x=0;x<2;x++){int d=x*N;double m=X[x][I(i,j)];
     double o1=n==3?(1-p[i])*X[0][I(d,j)]+p[i]*X[1][I(d,j)]-c:(1-p[i])*X[0][I(d,0)]+p[i]*X[1][I(d,0)]-c;
     double o2=n==3?(1-p[j])*X[0][I(i,d)]+p[j]*X[1][I(i,d)]-c:-1e9;
     double q=fmax(o1,o2);if(q>m+1e-14){ch=fmax(ch,q-m);X[x][I(i,j)]=q;}}
   rr++;}while(ch>1e-13&&rr<50);if(rr>maxr)maxr=rr;
  lo=1e9;hi=-1e9;
  #pragma omp parallel for reduction(min:lo) reduction(max:hi)
  for(size_t s=0;s<Z;s++)for(int x=0;x<2;x++){double d=X[x][s]-V[x][s];if(d<lo)lo=d;if(d>hi)hi=d;}
  double ref=lam>0?0:X[1][I(N-1,n==3?N-1:0)];
  #pragma omp parallel for
  for(size_t s=0;s<Z;s++)for(int x=0;x<2;x++)V[x][s]=X[x][s]-ref;
  if(hi-lo<1e-11&&(lam==0||fabs(hi)<1e-11))break;}
 g=lam>0?0:.5*(lo+hi)/h;
 /* checks on final V */
 #define H(x,i,j) V[x][I(i,j)]
 double minGood=1e9,ordv=0,E=1e9,Kd=0;long cont=0,nonth=0;double umin=1e9,umax=-1;
 for(int i=0;i<K;i++)for(int j=0;j<J;j++){double base=(1-p[i])*H(0,N,j)+p[i]*H(1,N,j);double s=H(1,i,j)-base; if(s<minGood)minGood=s; /* free look slack */
   if(n==3){double o1=(1-p[i])*H(0,0,j)+p[i]*H(1,0,j),o2=(1-p[j])*H(0,i,0)+p[j]*H(1,i,0);
    if(p[i]>=p[j]&&o2-o1>ordv)ordv=o2-o1;}
   }
 for(int j=0;j<J;j++){double q=fabs(H(0,N,j)-H(1,0,j)+c);if(q>Kd)Kd=q;}
 printf("a=%g c=%g de=%g lam=%g n=%d it=%d rounds=%d g in [%.10f,%.10f] h*g? min_free_look_slack_good=%.3e worst_order_violation=%.3e |K|=%.2e\n",a,c,de,lam,n,it,maxr,lo/h,hi/h,minGood,ordv,Kd);
 /* contact frontier on type-0 pairs: along ray (y+t,t), first contact m(y); and constancy of cutoff in largest belief */
 if(n==3){printf("  y(age/a): first bad-contact wait m(y), largest age u=y+m\n");
  for(double y=0;y<=4.01;y+=.25){int yi=(int)lround(y/de),t;int ok=1,hit=-1;for(t=0;yi+t<N;t++){int i=yi+t,j=t;double A=(1-p[i])*H(0,0,j)+p[i]*H(1,0,j)-c;int cc=H(0,i,j)-A<1e-9;if(cc&&hit<0)hit=t;if(hit>=0&&!cc)ok=0;}
   printf("  %.2f m=%.4f u=%.4f contact_after=%d\n",y,hit*de,y+hit*de,ok);}
  }
 if(lam>0)printf("  discounted value from bad/good, hidden stationary: %.8f %.8f\n",H(0,N-1,n==3?N-1:0),H(1,N-1,n==3?N-1:0));
 return 0;}
