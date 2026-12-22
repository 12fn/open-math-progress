// Floating exploration of all locations, no coverage guarantee.
#include <cmath>
#include <cstdio>
#include <algorithm>
using namespace std;
int solve(double a,double b,bool N,int n){
    double g=pow(1+a*a,1.5), h=pow(1+(a+b)*(a+b),1.5);
    double v=a*b*b*(g-8)*h/(4*g*(b*b*b-h));
    double m=b*b*(a+b)*g*(h-8)/(4*h*(g-b*b*b));
    double w=N?.25+v/h+m/g:1, d=N?(b*v-2*a)/(2+v+m):0;
    double mass[]={1.,1.,v,m}, px[]={1.,-1.,0.,0.},py[]={-a,-a,b,0.};
    double R=cbrt((m+2+v)/w);
    int mask=0;
    for(int j=0;j<=n;j++){
        double angle=M_PI*j/n;
        for(double f:{1.,.65,1.35}){
            double x=(j==0||j==n)?0:R*f*sin(angle),y=R*f*cos(angle);
            for(int it=0;it<32;it++){
                double F=x,G=y-d,X=1,Y=1,U=0;
                for(int i=0;i<4;i++){
                    double l=x-px[i],s=y-py[i],r2=l*l+s*s;
                    if(r2<1e-20){F=NAN;break;}
                    double k=mass[i]/(w*r2*sqrt(r2));
                    F-=k*l;G-=k*s;
                    X+=k*(3*l*l/r2-1);Y+=k*(3*s*s/r2-1);U+=3*k*l*s/r2;
                }
                double B=4-X-Y,C=X*Y-U*U;
                if(!isfinite(F)||fabs(C)<1e-14)break;
                if(fabs(F)+fabs(G)<1e-12){
                    if(B>0 && C>1e-10 && B*B-4*C>1e-9)
                        mask|=(fabs(x)>1e-5?4:(y< -a?1:2));
                    break;
                }
                double dx=(Y*F-U*G)/C,dy=(X*G-U*F)/C;
                double step=min(1.,R/sqrt(dx*dx+dy*dy));
                x-=step*dx;y-=step*dy;
            }
        }
    }
    return mask;
}
int main(){
    FILE* file=fopen("survey.csv","w");
    fprintf(file,"newton,a,t,mask\n");
    for(bool N:{true,false})for(int n:{16,36}){
        int na=3*n+2;
        int nb=n==16?32:120, nf=n==16?16:160;
        double sum=0,below=0,hit=0;
        int far=0;
        for(int i=0;i<na;i++){
            double a=sqrt(3.)*(i+.5)/na,r=sqrt(1+a*a),span=sqrt(3.)-a-r;
            for(int j=0;j<nb+nf;j++){
                double dt=j<nb?.1/nb:.9/nf;
                double t=j<nb?(j+.5)*dt:.1+(j-nb+.5)*dt;
                int mask=solve(a,r+t*span,N,n);
                double weight=dt*fabs(span);
                sum+=weight;
                if(mask&1)below+=weight;
                if(mask)hit+=weight;
                if(mask && j>=nb)far++;
                if(n==36)fprintf(file,"%d,%.10f,%.10f,%d\n",N,a,t,mask);
            }
        }
        printf("%s, %d by %d, below %.4f%% any %.4f%% hits beyond .1 %d\n",N?"Newton":"Printed",na,nb+nf,100*below/sum,100*hit/sum,far);
    }
    fclose(file);
}
