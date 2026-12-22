// Independent counter: quadtree + second-order Taylor exclusion + preconditioned uniqueness. No outward rounding.
#pragma once
#include <vector>
#include <cmath>
#include <algorithm>
#include <random>
#include <cstdio>
typedef double R;
struct Cfg{std::vector<R>a,m;R b;};           // sites (a,0), centre (0,-b)
struct Root{R x,y;int saddle;};
struct Res{std::vector<Root> z;int unresolved=0;long cells=0;int morse;};
static inline void field(const Cfg&c,R x,R y,R&P,R&Q,R&pxx,R&pxy,R&pyy){
 P=x;Q=y+c.b;pxx=1;pxy=0;pyy=1;
 for(size_t i=0;i<c.a.size();i++){R d=x-c.a[i],r2=d*d+y*y,r=sqrt(r2),w=c.m[i]/(r2*r);
  P-=w*d;Q-=w*y;pxx+=w*(3*d*d/r2-1);pxy+=3*w*d*y/r2;pyy+=w*(3*y*y/r2-1);}
}
static void rec(const Cfg&c,R x,R y,R h,int dep,Res&o,long cap){
 if(++o.cells>cap){o.unresolved++;return;}
 R rho=h*1.4142135623731;int inside=-1;int cnt=0;size_t n=c.a.size();
 for(size_t i=0;i<n;i++){R r=hypot(x-c.a[i],y);if(r<=1.05*rho){inside=i;cnt++;}}
 bool split=false;
 if(cnt>=2)split=true;
 else if(cnt==1){R di=hypot(x-c.a[inside],y)+rho;R near=c.m[inside]/(di*di),far=hypot(x,y+c.b)+rho;
  for(size_t i=0;i<n;i++)if((int)i!=inside){R r=hypot(x-c.a[i],y)-rho;far+=c.m[i]/(r*r);}
  if(near>far)return;split=true;}
 if(!split){
  R P,Q,A,B,C;field(c,x,y,P,Q,A,B,C);R L=0;
  for(size_t i=0;i<n;i++){R r=hypot(x-c.a[i],y)-rho;L+=6*c.m[i]/(r*r*r*r);}
  R tr=(A+C)/2,df=sqrt((A-C)*(A-C)/4+B*B);R nJ=std::max(fabs(tr+df),fabs(tr-df)),mn=std::min(fabs(tr+df),fabs(tr-df));
  R f=hypot(P,Q);
  if(f>nJ*rho+0.5*L*rho*rho)return;
  if(mn>0){R det=A*C-B*B;R sx=-(C*P-B*Q)/det,sy=-(A*Q-B*P)/det;
   if(std::max(fabs(sx),fabs(sy))>h+0.5*L*rho*rho/mn)return;
   if(L*rho*1.3<0.5*mn){ // unique in cell & slightly beyond
     R u=x,v=y;for(int it=0;it<60;it++){R p,q,a,b,d;field(c,u,v,p,q,a,b,d);R de=a*d-b*b;R dx=-(d*p-b*q)/de,dy=-(a*q-b*p)/de;u+=dx;v+=dy;if(!(hypot(u-x,v-y)<4*rho))break;if(fabs(dx)+fabs(dy)<1e-15*(fabs(u)+fabs(v)+1e-300))break;}
     if(fabs(u-x)<=h*(1+1e-7)&&fabs(v-y)<=h*(1+1e-7)){R p,q,a,b,d;field(c,u,v,p,q,a,b,d);
       for(auto&z:o.z)if(hypot(z.x-u,z.y-v)<1e-6*h)return;
       o.z.push_back({u,v,a*d-b*b<0});}
     return;}
  }
 }
 if(dep>70){o.unresolved++;return;}
 R q=h/2;rec(c,x-q,y-q,q,dep+1,o,cap);rec(c,x+q,y-q,q,dep+1,o,cap);rec(c,x-q,y+q,q,dep+1,o,cap);rec(c,x+q,y+q,q,dep+1,o,cap);
}
static Res countEq(const Cfg&c,long cap=3000000){Res o;R M=0,ext=c.b;for(size_t i=0;i<c.a.size();i++){M+=c.m[i];ext=std::max(ext,fabs(c.a[i]));}
 R E=ext+cbrt(M)+ext*0.1+1e-9; while((E-ext)<=M/((E-ext)*(E-ext)))E*=1.2; E*=2.3;
 rec(c,E*0.01234567,E*0.00765432,E,0,o,cap);int s=0;for(auto&z:o.z)s+=z.saddle?-1:1;o.morse=(s==1-(int)c.a.size());return o;}
