/* Written by the page builder. Floating-point value iteration on a time grid for three channels with common
   stationary probability a and relaxation times 1,1,kappa. Not a proof.
   Usage: family_lattice a kappa c h
   Compares all destinations with largest-belief rules (both may leave good channels). */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#define N 60                 /* ages 0..N steps, the last one absorbing */
#define A (2*(N+1))          /* hidden status: 2*age + state when left */
static double V[3][2][A][A],W[3][2][A][A],B[3][A];
static int up(int s){return s/2<N?s+2:s;}
int main(int m,char**v){
  if(m<5)return 1;
  double a=atof(v[1]),k[3]={1,1,atof(v[2])},c=atof(v[3]),h=atof(v[4]);
  double e[3],r[3][2];
  for(int i=0;i<3;i++){e[i]=exp(-h/k[i]);
    for(int x=0;x<2;x++)r[i][x]=a*h+(x-a)*k[i]*(1-e[i]);
    for(int s=0;s<A;s++)B[i][s]=a+((s&1)-a)*exp(-(s/2)*h/k[i]);}
  /* hidden pair of i: channels (i+1)%3 and (i+2)%3 */
  for(int greedy=0;greedy<2;greedy++){
    for(int i=0;i<3;i++)for(int x=0;x<2;x++)for(int s=0;s<A;s++)for(int t=0;t<A;t++)V[i][x][s][t]=0;
    double lo=0,hi=0;int it;
    for(it=0;it<20000;it++){
      lo=1e9;hi=-1e9;
      for(int i=0;i<3;i++)for(int x=0;x<2;x++){double p=a+(x-a)*e[i];
        for(int s=0;s<A;s++)for(int t=0;t<A;t++){int S=up(s),T=up(t);
          W[i][x][s][t]=r[i][x]+(1-p)*V[i][0][S][T]+p*V[i][1][S][T];}}
      /* changes at one instant, up to 6 */
      static double U[3][2][A][A];
      for(int q=0;q<6;q++){double ch=0;
        for(int i=0;i<3;i++)for(int x=0;x<2;x++)for(int s=0;s<A;s++)for(int t=0;t<A;t++){
          int j=(i+1)%3,l=(i+2)%3;double pj=B[j][s],pl=B[l][t],best=W[i][x][s][t];
          /* to j: its hidden pair is (l,i). to l: its hidden pair is (i,j) */
          if(!greedy||pj>=pl-1e-13){double u=(1-pj)*W[j][0][t][x]+pj*W[j][1][t][x]-c;if(u>best)best=u;}
          if(!greedy||pl>=pj-1e-13){double u=(1-pl)*W[l][0][x][s]+pl*W[l][1][x][s]-c;if(u>best)best=u;}
          ch=fmax(ch,best-W[i][x][s][t]);U[i][x][s][t]=best;}
        for(int i=0;i<3;i++)for(int x=0;x<2;x++)for(int s=0;s<A;s++)for(int t=0;t<A;t++)W[i][x][s][t]=U[i][x][s][t];
        if(ch==0)break;}
      double base=W[0][0][0][0];
      for(int i=0;i<3;i++)for(int x=0;x<2;x++)for(int s=0;s<A;s++)for(int t=0;t<A;t++){
        double d=W[i][x][s][t]-V[i][x][s][t];if(d<lo)lo=d;if(d>hi)hi=d;}
      for(int i=0;i<3;i++)for(int x=0;x<2;x++)for(int s=0;s<A;s++)for(int t=0;t<A;t++)V[i][x][s][t]=W[i][x][s][t]-base;
      if(hi-lo<1e-9*h)break;}
    printf("a=%g kappa=%g c0=%.5f c*=%.5f c=%.5f h=%g %-22s average in [%.8f, %.8f]\n",
      a,k[2],a*(2+k[2])/3,a,c,h,greedy?"largest belief only:":"any destination:",lo/h,hi/h);}
  return 0;}
