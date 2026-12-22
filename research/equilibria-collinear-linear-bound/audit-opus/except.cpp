// adversarial: discretise the exceptional continuum laws of Section 3.5 (F1=F2=0 on a whole arc), other shapes, large n
#include "count.hpp"
#include <cstring>
int main(){std::mt19937_64 g(5);auto N=[&](){return std::normal_distribution<double>()(g);};
 for(int kind=0;kind<4;kind++)for(int n:{4,8,12,16,24,32,48,64}){int best=0,bad=0,tot=0;double bb=0;
  for(int t=0;t<60;t++){Cfg c;c.b=1;double jit=(t%4)*.08;
   // physical: dnu = b|a|da/2 (kappa->physical unit) for vertical line; kinds: 0 uniform grid, 1 geometric grid, 2 uniform w/ perturbed b, 3 one-sided-weighted
   double Lm=(kind==1)?1:pow(10,-1+ (t%15)/5.0);
   int hlf=n/2;double q=1.15+.1*(t%15);
   for(int s=-1;s<=1;s+=2)for(int i=0;i<hlf;i++){double lo,hi;if(kind==1){hi=pow(q,-(i-hlf/2));lo=hi/q;if(i==hlf-1)lo=0;}else{lo=Lm*i/hlf*2;hi=Lm*(i+1)/hlf*2;}
     double a=s*sqrt((lo*lo+hi*hi)/2),m=(hi*hi-lo*lo)/4*exp(jit*N());if(kind==3&&s>0)m*=1.3;c.a.push_back(a);c.m.push_back(m);}
   if(kind==2)c.b*=exp(.5*N());
   std::vector<int>id(n);for(int i=0;i<n;i++)id[i]=i;std::sort(id.begin(),id.end(),[&](int x,int y){return c.a[x]<c.a[y];});
   Cfg d=c;for(int i=0;i<n;i++){d.a[i]=c.a[id[i]]+ (t%2?1e-3:0);d.m[i]=c.m[id[i]];}
   Res r=countEq(d,3000000);tot++;if(r.unresolved||!r.morse){bad++;continue;}if((int)r.z.size()>best){best=r.z.size();bb=Lm;}}
  printf("kind %d n=%d best=%d ratio=%.2f unusable=%d/%d\n",kind,n,best,best/(double)n,bad,tot);fflush(stdout);}
}
