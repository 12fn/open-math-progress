/* Referee's own. n=4, unrestricted lattice MDP as lattice3.c, for the order claim and g_4. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
int main(int k,char**v){double a=atof(v[1]),c=atof(v[2]),de=atof(v[3]),U=atof(v[4]);double b=1-a,h=a*de,e=exp(-de);int N=(int)(U/de+.5)+1,K=2*N;
 double*p=malloc(K*8);int*nx=malloc(K*4);for(int i=0;i<N;i++){double q=i==N-1?0:exp(-de*i);p[i]=a*(1-q);p[N+i]=a+b*q;nx[i]=i<N-1?i+1:i;nx[N+i]=nx[i]+N;}
 double P1[2]={a*(1-e),a+b*e},r[2]={a*(h-a*(1-e)),a*h+b*a*(1-e)};size_t Z=(size_t)K*K*K;
 double*V[2],*X[2];for(int x=0;x<2;x++){V[x]=calloc(Z,8);X[x]=calloc(Z,8);}
 #define I(i,j,l) (((size_t)(i)*K+(j))*K+(l))
 #define L(T,i,x,s) ((1-p[i])*T[0][s]+p[i]*T[1][s])
 double lo,hi;int it;for(it=0;it<5000;it++){
  #pragma omp parallel for
  for(int i=0;i<K;i++)for(int j=0;j<K;j++)for(int l=0;l<K;l++){size_t s=I(nx[i],nx[j],nx[l]);for(int x=0;x<2;x++)X[x][I(i,j,l)]=r[x]+(1-P1[x])*V[0][s]+P1[x]*V[1][s];}
  for(int rr=0;rr<20;rr++){double ch=0;
   #pragma omp parallel for reduction(max:ch)
   for(int i=0;i<K;i++)for(int j=0;j<K;j++)for(int l=0;l<K;l++)for(int x=0;x<2;x++){int d=x*N;double q=fmax(L(X,i,x,I(d,j,l)),fmax(L(X,j,x,I(i,d,l)),L(X,l,x,I(i,j,d))))-c,m=X[x][I(i,j,l)];if(q>m+1e-13){ch=fmax(ch,q-m);X[x][I(i,j,l)]=q;}}
   if(ch<1e-12)break;}
  lo=1e9;hi=-1e9;double ref=X[1][I(N-1,N-1,N-1)];
  #pragma omp parallel for reduction(min:lo) reduction(max:hi)
  for(size_t s=0;s<Z;s++)for(int x=0;x<2;x++){double d=X[x][s]-V[x][s];if(d<lo)lo=d;if(d>hi)hi=d;V[x][s]=X[x][s]-ref;}
  if(hi-lo<1e-9)break;}
 double ms=1e9,ov=-1e9;
 #pragma omp parallel for reduction(min:ms) reduction(max:ov)
 for(int i=0;i<K;i++)for(int j=0;j<K;j++)for(int l=0;l<K;l++){double s=V[1][I(i,j,l)]-L(V,i,1,I(N,j,l));if(s<ms)ms=s;if(p[i]>=p[j]){double o=L(V,j,0,I(i,0,l))-L(V,i,0,I(0,j,l));if(o>ov)ov=o;}}
 printf("n=4 a=%g c=%g de=%g it=%d g in [%.8f,%.8f] free look slack from good min=%.2e order violation max=%.2e\n",a,c,de,it,lo/h,hi/h,ms,ov);}
