// Best rule against the best single minimum size, floating point. phi=5, no age limit. Two single sizes are compared: at the full rate, and at the
// best of 40 constant rates up to the full one. usage: gain_table . Exit code 1 if a single size beats the best rule, or if a number quoted in the text changes.
#include "single.hpp"
#include <cstdio>
int bad=0; double top[2][2]={{0,0},{0,0}};
void row(double k,double phi,double m,double xb,double h,double R,bool atf1,double want=0){Par P{k,phi,m,xb,0};double r=atf1?R/rho(P,1,1/(1+h)):R/rho(P,1,1);Best B=best(P,r,h,300);double f,c,Y1=bestsingle(P,r,h,phi,f,c),lc=len(P,f,c),Yf=0,FF=0,f2,c2;for(int i=0;i<=40;i++){double F=phi*pow(1e-3,1-i/40.);double y=bestsingle(P,r,h,F,f2,c2,200);if(y>Yf){Yf=y;FF=F;}} if(isnan(B.Y)||isnan(Y1)){puts("nan");bad++;return;} if(B.Y<=0){printf("k=%.3g m=%.2g R=%g: no stock\n",k,m,R);return;}
 printf("k=%.3g m=%.2g R=%g: %-4s gain over best size at full rate %6.2f%%, at any single rate %6.2f%% (F=%.2g) k*ratio %.3g\n",k,m,R,pat(B.S).c_str(),100*(B.Y/Y1-1),100*(B.Y/Yf-1),FF,k*B.Y/Yf); if(B.Y<Y1*(1-1e-6)||B.Y<Yf*(1-1e-6)||B.nloc<1)bad++; if(want>0&&!(fabs(k*B.Y/Yf-want)<.004*want))bad++;
 if(!atf1&&k>=.66){int late=m>.55;top[late][0]=max(top[late][0],100*(B.Y/Y1-1));top[late][1]=max(top[late][1],100*(B.Y/Yf-1));}}
int main(){double ks[6]={1,.5,.25,.125,.0625,.04},w[6]={1.0236,.6128,.4158,.3112,.2574,.2366};for(int i=0;i<6;i++)row(ks[i],5,.5,0,.25,10,true,w[i]); puts("grid: phi=5 xb=.01 h=.25, R = lifetime output at f=1"); for(double R:{10.,50.})for(double k:{.4,.67,1.,2.})for(double m:{.4,.5,.6,.7,.8})row(k,5,m,.01,.25,R,false);
 printf("largest gains for K/M>=.67: m<=.5: %.2f%% (full rate) %.2f%% (any rate); m>=.6: %.2f%% %.2f%%\n",top[0][0],top[0][1],top[1][0],top[1][1]);
 printf("%s: %d\n",bad?"FAILED, bad rows":"ok, bad rows",bad);return bad>0;}
