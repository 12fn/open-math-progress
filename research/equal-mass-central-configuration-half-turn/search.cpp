// Floating point discovery only. Compile as C++17.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <random>
using V = std::array<double,14>;
using M = std::array<V,14>;
double eval(const V &p, V &f, M &a) {
    f=p; a={};
    for(int i=0;i<14;i++) a[i][i]=1;
    for(int i=0;i<14;i+=2) for(int j=0;j<14;j+=2)
        for(int s:{1,-1}) if(i!=j || s==-1){
            double d[]={p[i]-s*p[j],p[i+1]-s*p[j+1]};
            double r=d[0]*d[0]+d[1]*d[1];
            double c=1/(r*sqrt(r));
            for(int b=0;b<2;b++) {
                f[i+b]-=d[b]*c;
                for(int k=0;k<2;k++){
                    double t=c*((b==k)-3*d[b]*d[k]/r);
                    a[i+b][i+k]-=t; a[i+b][j+k]+=s*t;
                }
            }
        }
    f[1]=p[1]; a[1]={}; a[1][1]=1;
    double z=0; for(double h:f) z+=h*h;
    return z;
}
V solve(M a,V f){
    for(int k=0;k<14;k++){
        int t=k; for(int i=k+1;i<14;i++) if(fabs(a[i][k])>fabs(a[t][k])) t=i;
        std::swap(a[t],a[k]); std::swap(f[t],f[k]);
        double u=a[k][k];
        for(double &x:a[k]) x/=u;
        f[k]/=u;
        for(int i=0;i<14;i++) if(i!=k){
            u=a[i][k]; f[i]-=u*f[k];
            for(int j=k;j<14;j++) a[i][j]-=u*a[k][j];
        }
    }
    return f;
}
int main(){
    std::mt19937_64 rng(441);
    auto uni=[&](){return (rng()>>11)*0x1p-53;};
    for(int it=0;it<50000;it++){
        V p,f; M a;
        for(int i=0;i<14;i+=2){
            double theta=i?3.141592653589793*(i/2+uni()-0.5)/7:0;
            double r=0.3+2.5*uni();
            p[i]=r*cos(theta); p[i+1]=r*sin(theta);
        }
        for(int k=0;k<100;k++){
            double z=eval(p,f,a);
            if(z<1e-24){
                bool ok=std::abs(p[0])>0.1 && fabs(p[2]*p[3])>0.01;
                auto radius=[&](int i){return hypot(p[i],p[i+1]);};
                for(int i=0;i<14;i+=2) for(int j=0;j<i;j+=2)
                    ok &= fabs(radius(i)-radius(j))>0.001;
                if(ok){
                    fprintf(stderr,"trial %d\n",it);
                    for(int i=0;i<14;i+=2) printf("%.17g %.17g\n",p[i],p[i+1]);
                    return 0;
                }
                break;
            }
            V b=solve(a,f),q;
            double step=1;
            do{
                for(int i=0;i<14;i++) q[i]=p[i]-step*b[i];
                if(eval(q,f,a)<z) break;
                step*=0.5;
            }while(step>1e-7);
            if(step<=1e-7) break;
            p=q;
        }
    }
    return 1;
}
