// Free contact longitudes and one conic coefficient. No stationarity,
// symmetry, construction, or small-angle formula used in the search.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdlib>
using namespace std;
using Vec=array<double,3>;
constexpr double pi=3.14159265358979323846, rad=pi/180;
struct State {
    double cost=1e60, ecc=0, P=0, U=0, V=0;
    Vec point{};
    int sense=1;
    bool operator<(const State& b) const {return cost<b.cost;}
};
struct Problem{
    double a,b;
    State eval(Vec p,int sense) const {
        auto [m,d,z]=p;
        if(!(d>0 && d<pi))return {};
        double s=sin(d),c=cos(d),C=cos(m),S=sin(m);
        double U=b*C+z*a/s;
        double V=S*(a*c/s-b);
        double P=1+C*a*s-z*a*c/s;
        if(P<=0 || U*U+V*V>=P*P)return {};
        double h=sense/sqrt(P),cost=0;
        for(int j:{-1,1}){
            double co=C*c-j*S*s,si=S*c+j*C*s;
            double q=1+b*co+j*a*si;
            double dvR=h*(j*U*s-V*c)-(b*si-j*a*co);
            double dvT=(h-1)*q;
            cost+=sqrt(dvR*dvR+dvT*dvT);
        }
        return {cost,sqrt(U*U+V*V)/P,P,U,V,p,sense};
    }
    // Standard Nelder-Mead in three coordinates. Start with a feasible simplex.
    State descend(State seed) const {
        State v[4]={seed}; int sign=seed.sense;
        for(int i=0;i<3;i++){
            double step=i==2?.38:.105;
            for(int k=0;k<48;k++){
                Vec p=seed.point; p[i]+=step;
                v[i+1]=eval(p,sign);
                if(v[i+1].cost<1e59)break;
                step*=(k%2 ? -.5 : -1.);
            }
        }
        for(int iter=0;iter<300;++iter){
            sort(v,v+4);
            if(v[3].cost-v[0].cost<1e-13*v[0].cost)break;
            Vec mid{};
            for(int i=0;i<3;i++)for(int j=0;j<3;j++)mid[j]+=v[i].point[j]/3;
            auto probe=[&](double t){
                Vec p;for(int j=0;j<3;j++)p[j]=mid[j]+t*(mid[j]-v[3].point[j]);
                return eval(p,sign);
            };
            State r=probe(1);
            if(r<v[0])v[3]=min(r,probe(2));
            else if(r<v[2])v[3]=r;
            else{
                State w=probe(r<v[3]?.5:-.5);
                if(w<min(v[3],r))v[3]=w;
                else for(int i=1;i<4;i++){
                    Vec p;
                    for(int j=0;j<3;j++)p[j]=(v[0].point[j]+v[i].point[j])/2;
                    v[i]=eval(p,sign);
                }
            }
        }
        return *min_element(v,v+4);
    }
    State search() const{
        State best;
        for(int sign:{1,-1}){
            // One coarse-grid winner per sector and direction of flight.
            State seeds[4][3]{};
            for(int i=0;i<20;i++){
                double m=(i+.37)*pi/10;
                for(int j=1;j<30;j++){
                    double d=j*pi/30;
                    for(double z:{-2.,-1.,-.5,0.,.5,1.,2.}){
                        State v=eval({m,d,z},sign);
                        auto &seed=seeds[i/5][j/10];
                        seed=min(v,seed);
                    }
                }
            }
            for(auto &row:seeds)for(auto seed:row)
                if(seed.cost<1e59)best=min(best,descend(seed));
            // Extra generic near-apsidal starts at several length scales.
            if(sign==1)for(double d:{.02,.08,.25,.55,.9,1.3,1.57,1.95,2.55,3.03}){
                State seed;
                for(double z:{-1.,0.,.5,1.,1.5,2.,2.5})
                    seed=min(seed,eval({pi+.007,d,z},sign));
                if(seed.cost<1e59)best=min(best,descend(seed));
            }
        }
        return best;
    }
    void report(double x=0) const {
        State best=search();
        if(best.cost>=1e59)abort();
        double lo=2*a*sqrt(1-a)/(1+sqrt(1-a)),hi=2*a*sqrt(1+a)/(1+sqrt(1+a));
        int valid=b*b<1-a;
        double cmp=valid?lo:hi;
        printf("%.10g,%.11g,%.12g,%.12g,%.12g,%d,%.12g,%.10g,%.10g,%.10g,%.12g,%.12g,%.12g,%.12g,%.12g,%d,%.12g,%.12g,%.12g\n",
        hypot(a,b),2*atan2(a,b)/rad,a,b,x,valid,cmp,cmp/best.cost,lo/best.cost,hi/best.cost,
        best.cost,best.ecc,best.P,best.U,best.V,best.sense,best.point[0],best.point[1],best.point[2]);
    }
};
int main(int argc,char**){
    puts("e,deg,a,b,x,minus_ok,simple,ratio,formal_minus_ratio,plus_ratio,found,e_transfer,P,U,V,sense,m,d,z");
    if(argc==2){
        for(double k:{5.,10.,20.,40.,100.,200.,400.}){
            double x=2*k/(k*k+1);Problem{x*x*x,(k*k-1)/(k*k+1)}.report(x);
        }
        return 0;
    }
    for(double e:{.01,.1,.2,.3,.4,.5,.6,.7,.724,.74,.8,9./11,.85,.86,.87,.9,119./131,.95,.98,.99}){
        for(int i=-3;i<=36;i++){
            double deg=i==-3?.01:i==-2?.1:i==-1?1:i==0?2:i*5;
            Problem{e*sin(deg*rad/2),deg==180?0.:e*cos(deg*rad/2)}.report();
        }
    }
}
