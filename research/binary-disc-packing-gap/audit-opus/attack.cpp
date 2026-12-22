#include "common.h"
// random sampling + local descent for a violation of (2), minimising slack/(sum of gaps)
double val(int ty,double r,const double*w){for(int i=0;i<3;i++)if(w[i]<0||w[i]>1)return 1e9;double R[3],a[3];for(int i=0;i<3;i++)R[i]=i<ty?r:1;for(int i=0;i<3;i++)a[i]=R[(i+1)%3]+R[(i+2)%3]+w[i];
 if(area(a[0],a[1],a[2])<=1e-9)return 1e9;double s[2];int n=support(R,a,s);double g=w[0]+w[1]+w[2],m=1e9;if(g<1e-7)return 1e9;Par p=par(slabOf(r));
 for(int k=0;k<n;k++)if(s[k]>=-1e-12&&s[k]<r){bool ok=true;for(int i=0;i<3;i++)if(w[i]>2*s[k]+1e-9)ok=false;if(ok)m=min(m,slack(ty,r,p,w,s[k])/g);}return m;}
int main(int c,char**v){long N=atol(v[1]);mt19937_64 G(atoi(v[2]));uniform_real_distribution<double>U(0,1);normal_distribution<double>Q;long feas=0;double gm=1e9;
 for(int ty=0;ty<4;ty++)for(int sl=0;sl<11;sl++){double best=1e9,bw[4]={0};vector<array<double,5>>top;long f=0;
  for(long t=0;t<N;t++){double w[3],r=TB[sl][0]/1e4+(TB[sl][1]-TB[sl][0])/1e4*(t%7==0?0.:t%7==1?1.:U(G));double sc=pow(10,-4*U(G)*(t%3==0));for(int i=0;i<3;i++){w[i]=U(G)*sc;int q=int(U(G)*8);if(q==0)w[i]=0;
     if(q==1){int h=ty-(i<ty);if(h>=0&&h<3)w[i]=HH[h]+1e-9;}}
   double x=val(ty,r,w);if(x>1e8)continue;f++;if(top.size()<40||x<top.back()[0]){top.push_back({x,w[0],w[1],w[2],r});sort(top.begin(),top.end());if(top.size()>40)top.pop_back();}}
  for(auto T:top){double st=.05;while(st>1e-9){bool im=false;for(int k=0;k<60;k++){double w[3];for(int i=0;i<3;i++)w[i]=max(0.,T[1+i]+st*Q(G)*(U(G)<.6));double r=min(TB[sl][1]/1e4,max(TB[sl][0]/1e4+1e-12,T[4]+.05*st*Q(G)));double x=val(ty,r,w);if(x<T[0]){T={x,w[0],w[1],w[2],r};im=true;}}if(!im)st*=.5;}
   if(T[0]<best){best=T[0];for(int i=0;i<4;i++)bw[i]=T[1+i];}}
  feas+=f;gm=min(gm,best);printf("type %d slab %d feasible %ld min slack/gaps %.7f at w=(%.6f,%.6f,%.6f) r=%.6f\n",ty,sl,f,best,bw[0],bw[1],bw[2],bw[3]);fflush(stdout);}
 printf("TOTAL feasible %ld  global min of slack/(w0+w1+w2) = %.8f\n",feas,gm);}
