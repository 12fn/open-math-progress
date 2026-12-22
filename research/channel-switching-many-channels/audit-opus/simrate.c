/* Referee's own exact event simulation: n identical channels, round robin, leave only bad.
   kind 0 cool-off sigma, kind 1 call gap sigma (both in age units a). Beliefs from own bookkeeping;
   hidden states sampled from the true belief. Prints direct average reward and the loss k*w+c*z. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
static uint64_t s[4];static inline uint64_t rl(uint64_t x,int k){return x<<k|x>>(64-k);}
static inline double U(){uint64_t r=rl(s[1]*5,7)*9,t=s[1]<<17;s[2]^=s[0];s[3]^=s[1];s[1]^=s[2];s[0]^=s[3];s[2]^=t;s[3]=rl(s[3],45);return ((r>>11)+.5)*0x1p-53;}
int main(int q,char**v){double a=atof(v[1]),c=atof(v[2]);int n=atoi(v[3]);double sg=atof(v[4])*a;int kind=atoi(v[5]);double M=atof(v[6]);
 double b=1-a,d=b/a;s[0]=atoi(v[7]);s[1]=2;s[2]=3;s[3]=4;for(int i=0;i<99;i++)U();
 double left[64];for(int i=0;i<64;i++)left[i]=-1e9;int cur=0;double t=0;int x=0;double G=1-b*c/a/a,k=1-c/a/a;
 double m1=0,m2=0,l1=0,l2=0,nu=0,wT=0;int B=100;
 for(int bl=-1;bl<B;bl++){double T0=t,gd=0,bd=0,zP=0;long N=0;
  for(long it=0;it<(long)(M/B);it++){double e=t;int nx=(cur+1)%n;double tm=kind?e+sg:fmax(e,left[nx]+sg);
   for(;;){if(x){double D=-log(U())/d;gd+=D;t+=D;x=0;}if(t>=tm)break;double D=-log(U());if(t+D>=tm){bd+=tm-t;t=tm;break;}bd+=D;t+=D;x=1;}
   left[cur]=t;cur=nx;double P=exp(-(t-left[nx])/a);x=U()<a*(1-P);N++;zP+=P;}
  if(bl<0)continue;double T=t-T0,g=(gd-c*N)/T,L=(k*bd+c*zP)/T;m1+=g;m2+=g*g;l1+=L;l2+=L*L;nu+=N/T;wT+=bd/T;}
 m1/=B;l1/=B;m2=sqrt(fmax(0,m2/B-m1*m1)/(B-1));l2=sqrt(fmax(0,l2/B-l1*l1)/(B-1));double r=2*b/(1+b),lead=b*c/a/a*pow(r,n-1);
 printf("a=%g c=%g n=%d s=%g %s direct=%.7f(%.1e) G-loss=%.8f loss=%.4e(%.0e) loss/lead=%.4f(%.4f) w/lead=%.2e nu=%.5f nu*=%.5f\n",a,c,n,sg/a,kind?"gap":"cool",m1,m2,G-l1,l1,l2,l1/lead,l2/lead,wT/B/lead,nu/B,b/a/a);}
