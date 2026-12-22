// Floating-point discovery only, following the earlier fourteen-body search.
// usage: ./search k rings exponent center trials [seed]
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <array>
using namespace std;
constexpr int M=40;
using V=array<double,M>;
using A=array<V,M>;
int k,n,s,center;
double cs[300],sn[300];
double eval(const V &p,V &f,A *J){
    f=p;
    if(J){
        *J={};
        for(int i=0;i<n;i++) (*J)[i][i]=1;
    }
    for(int i=0;i<n;i+=2) for(int j=-2*center;j<n;j+=2) {
        for(int t=(j==i);t<(j<0?1:k);t++){
            double c=cs[t],d=sn[t];
            double x=p[i],y=p[i+1];
            if(j>=0) {
                x-=c*p[j]-d*p[j+1];
                y-=d*p[j]+c*p[j+1];
            }
            double r=x*x+y*y, a=s?1/(r*sqrt(r)):1/r;
            f[i]-=a*x; f[i+1]-=a*y;
            if(J){
                double b=(s+2)*a/r;
                double xx=a-b*x*x,xy=-b*x*y,yy=a-b*y*y;
                V &u=(*J)[i],&v=(*J)[i+1];
                u[i]-=xx;u[i+1]-=xy;v[i]-=xy;v[i+1]-=yy;
                if(j>=0){
                    u[j]+=xx*c+xy*d; u[j+1]+=xy*c-xx*d;
                    v[j]+=xy*c+yy*d; v[j+1]+=yy*c-xy*d;
                }
            }
        }
    }
    f[1]=p[1];if(J){(*J)[1]={};(*J)[1][1]=1;}
    double z=0;for(int i=0;i<n;i++)z+=f[i]*f[i];return z;
}
V solve(A &a,V f){
    for(int i=0;i<n;i++){
        int t=i;for(int j=i+1;j<n;j++)if(abs(a[j][i])>abs(a[t][i]))t=j;
        swap(a[t],a[i]);swap(f[t],f[i]);
        for(int j=i+1;j<n;j++){
            double u=a[j][i]/a[i][i]; f[j]-=u*f[i];
            for(int l=i+1;l<n;l++)a[j][l]-=u*a[i][l];
        }
    }
    for(int i=n-1;i>=0;i--){
        for(int j=i+1;j<n;j++)f[i]-=a[i][j]*f[j];
        f[i]/=a[i][i];
    }
    return f;
}
int main(int argc,char**argv){
    if(argc<6)return 2;
    k=atoi(argv[1]);n=2*atoi(argv[2]);s=atoi(argv[3]);center=atoi(argv[4]);
    if(k<2||k>300||n>M||n<6)return 2;
    mt19937_64 rng(argc>6?atoi(argv[6]):441);
    auto rand01=[&](){return (rng()>>11)*0x1p-53;};
    double stepangle=2*acos(-1.)/k;
    for(int t=0;t<k;t++){cs[t]=cos(stepangle*t);sn[t]=sin(stepangle*t);}
    for(int it=0;it<atoi(argv[5]);it++){
        V p={},f,q={};A a;
        for(int i=0;i<n;i+=2){
            double arg=i?stepangle*(i+2*rand01()-1)/n:0;
            double r=(0.12+rand01())*pow(k*n/2.,1./(s+2));
            p[i]=r*cos(arg);p[i+1]=r*sin(arg);
        }
        for(int pass=0;pass<80;pass++){
            double z=eval(p,f,&a);
            V b=solve(a,f);
            double err=0;
            for(int i=0;i<n;i++)err+=abs(b[i]);
            if(!(err<1e6))break;
            if(z<1e-19 && err<1e-6){
                bool ok=abs(p[0])>0.05;
                double sine=0;
                for(int i=0;i<n;i+=2){
                    sine=max(sine,abs(sin(k*atan2(p[i+1],p[i]))));
                    for(int j=0;j<i;j+=2)
                        ok &= abs(hypot(p[i],p[i+1])-hypot(p[j],p[j+1]))>1.e-6;
                }
                if(ok && sine>0.001){
                    printf("%d %d %d %d",k,n/2,s,center);
                    for(int i=0;i<n;i++)printf(" %.17g",p[i]);
                    printf("\n");
                    fprintf(stderr,"found k=%d m=%d s=%d c=%d at %d\n",k,n/2,s,center,it);
                    return 0;
                }
                break;
            }
            double step=1;
            do{
                for(int i=0;i<n;i++)q[i]=p[i]-step*b[i];
                if(eval(q,f,nullptr)<z)break;
                step*=.5;
            }while(step>1e-6);
            if(step<=1e-6)break;
            p=q;
        }
    }
    return 1;
}
