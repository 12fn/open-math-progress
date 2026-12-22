/* Independent full 3-queue simulator of the actual protocol (no potential-service shortcut:
   a user transmits only if its real queue is nonempty and its access coin is on; the received
   set is drawn from the law (1) conditional on the transmitting set). Late Bernoulli arrivals.
   args: eps delta p1 p2 p3 a1 a2 b slots seed start3
   eps=0 independent pair, eps=1 shared bit; P(u1,u2)=(1+eps*(2u1-1)(2u2-1))/4.
   user 3: 4/5 alone, delta in company.  */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
static uint64_t s[4];
static uint64_t rl(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
static uint64_t nx(void){uint64_t r=rl(s[1]*5,7)*9,t=s[1]<<17;s[2]^=s[0];s[3]^=s[1];s[1]^=s[2];s[0]^=s[3];s[2]^=t;s[3]=rl(s[3],45);return r;}
static double U(void){return (nx()>>11)*0x1p-53;}
int main(int c,char**v){
  double eps=atof(v[1]),de=atof(v[2]),p[3],l[3];for(int i=0;i<3;i++){p[i]=atof(v[3+i]);l[i]=atof(v[6+i]);}
  uint64_t n=strtoull(v[9],0,10),z=strtoull(v[10],0,10);
  for(int i=0;i<4;i++){z+=0x9e3779b97f4a7c15ull;uint64_t x=z;x=(x^(x>>30))*0xbf58476d1ce4e5b9ull;x=(x^(x>>27))*0x94d049bb133111ebull;s[i]=x^(x>>31);}
  long q[3]={0,0,atol(v[11])};uint64_t hit=0,e12=0,none=0,zeros=0;double sum3=0;long mx=0;
  uint64_t cnt=0;
  for(uint64_t t=0;t<n;t++){
    if(t%(n/5)==0)printf("  t=%llu Q=(%ld,%ld,%ld)\n",(unsigned long long)t,q[0],q[1],q[2]);
    e12+=(q[0]==0&&q[1]==0);zeros+=(q[2]==0);sum3+=q[2];if(q[2]>mx)mx=q[2];
    int T[3],W[3]={0,0,0};for(int i=0;i<3;i++)T[i]=q[i]>0&&U()<p[i];
    if(T[0]&&T[1]){double x=U();double same=(1+eps)/4;W[0]=x<same||(x>=2*same&&x<2*same+(1-eps)/4);W[1]=x<same||x>=2*same+(1-eps)/4;}
    else if(T[0])W[0]=U()<.5; else if(T[1])W[1]=U()<.5;
    if(T[2])W[2]=U()<((T[0]||T[1])?de:.8);
    none+=!(T[0]||T[1]);
    for(int i=0;i<3;i++){q[i]-=W[i];q[i]+=U()<l[i];}
  }
  printf("  end Q=(%ld,%ld,%ld) max3=%ld mean3=%.2f P(Q3=0)=%.5f P(Q1=Q2=0)=%.6f P(1,2 silent)=%.6f drift3=%.6f\n",q[0],q[1],q[2],mx,sum3/n,(double)zeros/n,(double)e12/n,(double)none/n,(double)q[2]/n);
}
