/* Referee's own. 3 channels rates u=v=(1,1,R). Label kept. Lattice step h (real time). Hidden state code type*N+age.
   mode 0: unrestricted optimum; mode 1: only a highest belief may be chosen (ties free), never leave good;
   mode 2: highest belief only, but leaving good allowed. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <omp.h>
int main(int k,char**v){double c=atof(v[1]),h=atof(v[2]),U=atof(v[3]),R=atof(v[4]);int mode=atoi(v[5]);int N=(int)(U/h)+1,K=2*N;double u[3]={1,1,R};
 double*p[3];double P[3][2],r[3][2];int*nx=malloc(K*4);for(int i=0;i<K;i++)nx[i]=(i%N)<N-1?i+1:i;
 for(int l=0;l<3;l++){p[l]=malloc(K*8);double kk=1/(2*u[l]);for(int i=0;i<N;i++){double q=.5*exp(-i*h/kk);p[l][i]=.5-q;p[l][N+i]=.5+q;}
  double e=exp(-h/kk);P[l][0]=.5*(1-e);P[l][1]=.5*(1+e);r[l][0]=.5*(h-kk*(1-e));r[l][1]=.5*(h+kk*(1-e));}
 size_t Z=(size_t)K*K;double*V[3][2],*X[3][2];for(int l=0;l<3;l++)for(int x=0;x<2;x++){V[l][x]=calloc(Z,8);X[l][x]=calloc(Z,8);}
 int o[3][2]={{1,2},{0,2},{0,1}};double lo,hi;int it;
 #define I(i,j) ((size_t)(i)*K+(j))
 for(it=0;it<100000;it++){
  #pragma omp parallel for collapse(2)
  for(int l=0;l<3;l++)for(int i=0;i<K;i++)for(int j=0;j<K;j++){size_t s=I(nx[i],nx[j]);for(int x=0;x<2;x++)X[l][x][I(i,j)]=r[l][x]+(1-P[l][x])*V[l][0][s]+P[l][x]*V[l][1][s];}
  for(int rr=0;rr<30;rr++){double ch=0;
   #pragma omp parallel for collapse(2) reduction(max:ch)
   for(int l=0;l<3;l++)for(int i=0;i<K;i++)for(int j=0;j<K;j++)for(int x=0;x<2;x++){if(mode==1&&x)continue;double m=X[l][x][I(i,j)],q=-1e9;int d=x*N;
     for(int t=0;t<2;t++){int n=o[l][t],w=o[l][1-t];double pn=t?p[n][j]:p[n][i],pw=t?p[w][i]:p[w][j];int cw=t?i:j;
      if(mode&&pn<pw-1e-12)continue; /* new selection n; hidden = {l with code d, w with code cw} in the order o[n] */
      size_t s=o[n][0]==l?I(d,cw):I(cw,d);double z=(1-pn)*X[n][0][s]+pn*X[n][1][s]-c;if(z>q)q=z;}
     if(q>m+1e-13){ch=fmax(ch,q-m);X[l][x][I(i,j)]=q;}}
   if(ch<1e-12)break;}
  lo=1e9;hi=-1e9;
  #pragma omp parallel for collapse(2) reduction(min:lo) reduction(max:hi)
  for(int l=0;l<3;l++)for(int x=0;x<2;x++)for(size_t s=0;s<Z;s++){double d=X[l][x][s]-V[l][x][s];if(d<lo)lo=d;if(d>hi)hi=d;}
  double ref=X[0][1][Z-1];
  #pragma omp parallel for collapse(2)
  for(int l=0;l<3;l++)for(int x=0;x<2;x++)for(size_t s=0;s<Z;s++)V[l][x][s]=X[l][x][s]-ref;
  if(hi-lo<1e-10)break;}
 double sl=1e9;for(int l=0;l<3;l++)for(int i=0;i<K;i++)for(int j=0;j<K;j++)for(int t=0;t<2;t++){int n=o[l][t];double pn=t?p[n][j]:p[n][i];int cw=t?i:j;size_t s=o[n][0]==l?I(N,cw):I(cw,N);double z=V[l][1][I(i,j)]-((1-pn)*V[n][0][s]+pn*V[n][1][s]-c);if(z<sl)sl=z;}
 printf("c=%g h=%g R=%g mode=%d it=%d g in [%.8f,%.8f] min slack of leaving good=%.4f (c=%g)\n",c,h,R,mode,it,lo/h,hi/h,sl,c);}
