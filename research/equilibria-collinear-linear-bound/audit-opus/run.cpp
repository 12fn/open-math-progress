#include "count.hpp"
#include <map>
#include <set>
#include <cstring>
#include <ctime>
#include <tuple>
struct Stat{int maxtot=0,maxlow=0,badlower=0,morsebad=0,unres=0,N=0;double maxsq=0;Cfg best;double byb[3]={0,0,0};int maxlowgap=0;};
void upd(Stat&s,const Cfg&c,const Res&r,int ob){s.N++;if(r.unresolved){s.unres++;return;}if(!r.morse){s.morsebad++;return;}
 int n=c.a.size(),low=0;std::map<int,int>g;std::set<std::tuple<int,long>>sq;
 for(auto&z:r.z){if(z.y<0){low++;continue;}double d0=1e300;int gap=0;for(double a:c.a){d0=std::min(d0,fabs(z.x-a));gap+=a<z.x;}
  if(10*z.y<=d0){g[gap]++;continue;}
  // Section 2.2 nearest distance claim + occupied squares rho=.05
  double d=hypot(d0,z.y);if(!(z.y<=d&&d<=sqrt(101.)*z.y))printf("NEAREST FAIL\n");
  int j=(int)floor(log2(z.y));double q=.05*pow(2,j);sq.insert({j*1000+(int)((z.y-pow(2,j))/q),(long)floor(z.x/q)});}
 if(low!=1)s.badlower++;for(auto&k:g)s.maxlowgap=std::max(s.maxlowgap,k.second);
 s.maxsq=std::max(s.maxsq,sq.size()/(double)n);s.byb[ob]=std::max(s.byb[ob],(double)r.z.size());
 if((int)r.z.size()>s.maxtot){s.maxtot=r.z.size();s.best=c;}}
int main(int ac,char**av){double secs=atof(av[1]);std::mt19937_64 g(777);auto U=[&](double a,double b){return a+(b-a)*std::uniform_real_distribution<double>(0,1)(g);};auto N=[&](){return std::normal_distribution<double>()(g);};
 for(int n=2;n<=12;n++){Stat s;
  for(int ob=0;ob<3;ob++){Cfg cur;int cv=-1;clock_t t0=clock();long it=0;
   while((clock()-t0)/(double)CLOCKS_PER_SEC<secs/3){Cfg c;it++;
    bool fresh=cv<0||U(0,1)<.25;
    if(fresh){int ty=g()%5;double x=0;double sp=U(0,ty==1?6:1.5);for(int i=0;i<n;i++){x+=ty==2?1:exp(U(-sp,sp));c.a.push_back(x);}
      double sc=exp(U(-3,3)),sh=c.a[0]+(x-c.a[0])*(ty==3?U(-1,2):U(.0,1.));
      double tm=exp(U(-5,3));for(int i=0;i<n;i++){c.a[i]=(c.a[i]-sh)*sc/n;double gg=i==0?c.a.size():1;(void)gg;}
      for(int i=0;i<n;i++){double e=i?fabs(c.a[i]-c.a[i-1]):fabs(c.a[1]-c.a[0]);if(i+1<n)e=std::min(e,fabs(c.a[i+1]-c.a[i]));
        double m=ty==4?tm*(fabs(c.a[i])+.01)*e:tm*e*e*e*exp(N()*U(0,2));c.m.push_back(m);}
      double lo[3]={-9,-2.5,1},hi[3]={-2.5,1,6};c.b=exp(U(lo[ob],hi[ob]));}
    else{c=cur;double st=exp(U(-5,0));for(auto&m:c.m)if(U(0,1)<.6)m*=exp(st*N());for(int i=0;i<n;i++)if(U(0,1)<.6){double e=1e300;if(i)e=c.a[i]-c.a[i-1];if(i+1<n)e=std::min(e,c.a[i+1]-c.a[i]);c.a[i]+=.4*st*e*U(-1,1);}
      double lb=log(c.b)+st*N();double lo[3]={-9,-2.5,1},hi[3]={-2.5,1,6};c.b=exp(std::min(hi[ob],std::max(lo[ob],lb)));double sh=st*.1*N();for(auto&a:c.a)a+=sh;}
    bool ok=1;for(int i=1;i<n;i++)if(c.a[i]<=c.a[i-1])ok=0;if(!ok)continue;
    Res r=countEq(c,400000);upd(s,c,r,ob);if(r.unresolved||!r.morse)continue;if((int)r.z.size()>=cv){cv=r.z.size();cur=c;}
   }}
  printf("n=%2d N=%6d unresolved=%d morsebad=%d badlower=%d maxroots=%d (b small %g med %g large %g) 3n-1=%d maxLowPerGap=%d maxOccSquares/n=%.2f\n",n,s.N,s.unres,s.morsebad,s.badlower,s.maxtot,s.byb[0],s.byb[1],s.byb[2],3*n-1,s.maxlowgap,s.maxsq);fflush(stdout);
 }}
