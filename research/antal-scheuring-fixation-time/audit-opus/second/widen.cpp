// Extra search across arbitrary positive affine fitnesses (including the
// nonnegative payoff subdomain). Variables are endpoint ratios and f_n/f_1.
#include <cmath>
#include <vector>
#include <random>
#include <iostream>
#include <iomanip>
#include <algorithm>
using namespace std;
struct Result {double t,A,B;};
struct Point {double x,y,z;};
Result test(int N,Point p){
    // x=log(-N log r_1), y=log(N log r_n), z=log((N-1)*f_n/f_1).
    // clip to the nonnegative payoff domain (a>=0,d>=0).
    const int n=N-1;
    double l=exp(p.x)/N, r=exp(p.y)/N;
    double z=clamp(p.z,0.,max(0.,2*log(n)-l-r));
    if(l+r>2*log(n))return {1e20,0,0};
    double u=exp(-l),v=exp(r),s=exp(z)/n;
    vector<double> q(N),left(N);
    q[0]=1;double sum=1;
    for(int j=1;j<=n;j++){
        left[j]=sum;
        q[j]=q[j-1]*((n-j)*u+(j-1)*s*v)/((n-j)+(j-1)*s);
        sum+=q[j];
        if(!(q[j]>1e-110&&q[j]<1e110))return {1e20,0,0};
    }
    double right=0,t=0;
    for(int i=n;i>0;--i){
        right+=q[i];
        t+=left[i]*right*(1/((N-i)*q[i])+1/(i*q[i-1]));
    }
    return {t/(sum*n),N/sum,N*q[n]/sum};
}
double loss(Result g){
    double w=min(g.A,g.B);
    if(w<=0) return 1e20;
    return log(g.t)+max(0.,-2*log(w));
}
int main(){
    mt19937_64 gen(36121);
    auto U=[&](){return generate_canonical<double,53>(gen);};
    cout<<setprecision(12)<<"N trials feasible best_feasible_ratio log(N*l) log(N*r) z A B\n";
    // Random search with a mix of boundary and interior shapes + direct
    // pattern search at reduced losses. l=-log r_1, r=log r_n.
    for(int N=4;N<=2494;N++){
        int tries=(N%100==0||N>=2487||N==149||N==150)?1800:64;
        int feasible=0; Result best{1e20,0,0}; Point arg{};
        auto record=[&](Point p){
            Result g=test(N,p);
            if(min(g.A,g.B)>1+1e-10){
                ++feasible;
                if(g.t<best.t){arg=p;best=g;}
            }
            return loss(g);
        };
        for(int j=0;j<tries;j++){
            Point p{log(0.05)+U()*log(900),log(0.04)+U()*log(20*N),U()*2*log(N-1)};
            if(j%4==0)p.z=0;
            if(j%4==1)p.z=U()*0.02;
            if(j%4==2)p.z=2*log(N-1);
            if(j%8==3)p={log(3+5*U()),log(.18*N+.5*N*U()),.2*U()};
            double val=record(p);
            if(tries>100 && j<24 && val<5){
                for(double d=.7;d>1e-6;d*=.55){
                    for(int rep=0;rep<8;++rep){
                        Point old=p;double initial=val;
                        for(Point v:vector<Point>{{1,0,0},{0,1,0},{0,0,1},{1,1,0},{0,-1,1},{1,1,-1}}){
                            for(int sign:{-1,1}){
                                Point q{old.x+sign*d*v.x,old.y+sign*d*v.y,old.z+sign*d*v.z};
                                if(q.x<-2 || q.x>5 || q.y<-4 || q.z<0) continue;
                                double value=record(q);
                                if(value<val){val=value;p=q;}
                            }
                        }
                        if(val==initial)break;
                    }
                }
            }
        }
        cout<<N<<" "<<tries<<" "<<feasible<<" "<<best.t<<" "<<arg.x<<" "<<arg.y<<" "<<arg.z<<" "<<best.A<<" "<<best.B<<"\n";
    }
}
