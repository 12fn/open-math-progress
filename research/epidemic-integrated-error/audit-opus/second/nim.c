/* quad precision (aarch64 long double = 113 bit) Taylor integrator of v'=-Sv+(1-v)o(Bv), in v itself */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef long double Q;
#define K 24
#define G 8
static Q gx[G]={-0.96028985649753623168356086856947299L,-0.79666647741362673959155393647583044L,-0.52553240991632898581773904918924635L,-0.18343464249564980493947614236018398L,0.18343464249564980493947614236018398L,0.52553240991632898581773904918924635L,0.79666647741362673959155393647583044L,0.96028985649753623168356086856947299L};
static Q gw[G]={0.10122853629037625915253135430996219L,0.22238103445337447054435599442624088L,0.31370664587788728733796220198660131L,0.36268378337836198296515044927719561L,0.36268378337836198296515044927719561L,0.31370664587788728733796220198660131L,0.22238103445337447054435599442624088L,0.10122853629037625915253135430996219L};
Q rd(){char s[400];if(scanf("%399s",s)!=1)exit(9);return strtold(s,0);}
/* input: N mode; B; d; vinf(first block n); v0(N); w; w2; Tend_tau
 mode0: compare v with q vinf, slope w (and alt slope w2). mode1: N=2n, compare block1 with block2 */
int main(){int N,mode;scanf("%d %d",&N,&mode);int n=mode?N/2:N;
 static Q B[20][20],d[20],vi[20],v[20],c[20][K+1],b[20][K+1];
 for(int i=0;i<N;i++)for(int j=0;j<N;j++)B[i][j]=rd();
 for(int i=0;i<N;i++)d[i]=rd();for(int i=0;i<n;i++)vi[i]=rd();for(int i=0;i<N;i++)v[i]=rd();
 Q w=rd(),w2=rd(),T=rd()/w,t=0,a2=0,c0=0;for(int i=0;i<n;i++){a2+=vi[i]*vi[i];c0+=vi[i]*v[i];}
 Q a=sqrtl(a2);c0/=a2;Q L0=rd();if(mode)L0=0;Q L0a=rd();
 Q I1=0,I2=0,Iz=0,sE=0,sC=0,sA=0,tsup=0;long st=0;Q sz=0,E0=0;
 while(t<T){st++;
  for(int i=0;i<N;i++)c[i][0]=v[i];
  for(int k=0;k<K;k++){for(int i=0;i<N;i++){Q s=0;for(int j=0;j<N;j++)s+=B[i][j]*c[j][k];b[i][k]=s;}
   for(int i=0;i<N;i++){Q s=b[i][k]-d[i]*c[i][k];for(int m=0;m<=k;m++)s-=c[i][m]*b[i][k-m];c[i][k+1]=s/(k+1);}}
  Q m0=0,m1=0,m2=0;for(int i=0;i<N;i++){m0=fmaxl(m0,fabsl(v[i]));m1=fmaxl(m1,fabsl(c[i][K]));m2=fmaxl(m2,fabsl(c[i][K-1]));}
  Q h=fminl(powl(1e-28L*m0/(m1+1e-4900L),1.0L/K),powl(1e-28L*m0/(m2+1e-4900L),1.0L/(K-1)));
  if(h>0.02L/w)h=0.02L/w; if(t+h>T)h=T-t+1e-30L;
  for(int g=-1;g<G;g++){Q x=g<0?0:h*(1+gx[g])/2;Q y[20];
   for(int i=0;i<N;i++){Q s=c[i][K];for(int k=K-1;k>=0;k--)s=s*x+c[i][k];y[i]=s;}
   Q q,qa,cc=0,E=0,z=0;Q tt=t+x;
   if(mode){for(int i=0;i<n;i++)E+=(y[i]-y[n+i])*(y[i]-y[n+i]);q=qa=0;}
   else{q=1/(1+expl(-(L0+w*tt)));qa=1/(1+expl(-(L0a+w2*tt)));
    for(int i=0;i<n;i++)cc+=vi[i]*y[i];cc/=a2;
    for(int i=0;i<n;i++){Q u=y[i]-q*vi[i];E+=u*u;u=y[i]-cc*vi[i];z+=u*u;}}
   E=sqrtl(E)/a;z=sqrtl(z)/a;if(g>=0){I1+=gw[g]*h/2*E;I2+=gw[g]*h/2*E*E;Iz+=gw[g]*h/2*z;}
   if(E>sE){sE=E;tsup=tt*w;}
   if(!mode){if(fabsl(cc-q)>sC)sC=fabsl(cc-q);Q r=sqrtl((cc-qa)*(cc-qa)+z*z);if(r>sA)sA=r;}
  }
  for(int i=0;i<N;i++){Q s=c[i][K];for(int k=K-1;k>=0;k--)s=s*h+c[i][k];v[i]=s;}
  t+=h;}
 Q res=0;for(int i=0;i<n;i++)res=fmaxl(res,fabsl(v[i]/vi[i]-1));
 printf("%.15Lg %.15Lg %.15Lg %.15Lg %.15Lg %.15Lg %.8Lg %ld %.3Lg\n",I1,I2,Iz,sE,sC,sA,tsup,st,res);}
