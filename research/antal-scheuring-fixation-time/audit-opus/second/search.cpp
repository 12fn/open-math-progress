// One-dimensional constrained search. In k=N-i coordinates use
// f=k+h, g=(1-w/N)(k+h)+v. At fixed w and h solve N*rhoB=1 by Newton.
#include <cmath>
#include <iostream>
#include <iomanip>
#include <vector>
#include <algorithm>
using namespace std;
using real_t=long double;
struct Game {real_t w,v,A,B,t;};
Game evaluate(int N,real_t h,real_t w,real_t v){
    real_t u=1-w/N;
    vector<real_t> q(N),left(N);
    q[0]=1; real_t sum=1;
    for(int i=1;i<N;i++){
        left[i]=sum;
        q[i]=q[i-1]*(u+v/(N-i+h));
        sum+=q[i];
    }
    real_t right=0,t=0;
    for(int i=N-1;i>0;--i){
        right+=q[i];
        t+=left[i]*right*(1/((N-i)*q[i])+1/(i*q[i-1]));
    }
    return {w,v,N/sum,N*q[N-1]/sum,t/(sum*(N-1))};
}
Game boundary(int N,real_t h,real_t w,real_t level=1){
    real_t u=1-w/N, v=w*(1+h)/N;
    for(int repeat=0;repeat<70;repeat++){
        // Sum products of reciprocal ratios starting at k=1,
        // from the inside out. The sum decreases convexly in v.
        real_t s=1,ds=0;
        for(int k=N-1;k>=1;k--){
            real_t f=k+h, inv=f/(u*f+v);
            s*=inv;
            ds=ds*inv-s/(u*f+v);
            s+=1;
        }
        real_t step=(N/level-s)/ds;
        v+=step;
        if(fabsl(step)<1e-18L*(1+fabsl(v))) break;
    }
    return evaluate(N,h,w,v);
}
Game optimize(int N,real_t h,real_t lo,real_t hi,real_t level=1){
    auto fun=[=](real_t w){return boundary(N,h,w,level);};
    const real_t a=(sqrtl(5)-1)/2;
    auto x=fun(hi-a*(hi-lo)),y=fun(lo+a*(hi-lo));
    for(int i=0;i<51;i++){
        if(x.t<y.t){hi=y.w;y=x;x=fun(hi-a*(hi-lo));}
        else {lo=x.w;x=y;y=fun(lo+a*(hi-lo));}
    }
    return x.t<y.t?x:y;
}
void show(int n, real_t h,Game g){
    real_t u=1-g.w/n, c=(u*(1+h)+g.v)/(n-1);
    cout<<n<<" "<<h<<" "<<g.w<<" "<<g.v<<" "<<g.A<<" "<<g.B<<" "<<g.t
        <<"   "<<h/(n-1)<<" "<<1+h/(n-1)<<" "<<c<<" "<<u+c<<'\n';
}
int main(){
    cout<<setprecision(15)<<"N h w v N*A N*B T/T0    a b c d\n";
    for(int n : {2500,2495,2494,2493,2492,2491,2490,2480,2400,2300,2000})
        show(n,0,optimize(n,0,4,9));
    for(real_t h:{-0.999L,-0.99L,-0.5L,0.0L,1e-7L,0.0001L,0.001L,0.01L,0.1L,1.0L,10.0L,100.0L,1000.0L})
        show(2493,h,optimize(2493,h,4,9));
    for(real_t s:{1.0000001L,1.000001L,1.00001L,1.001L,1.01L})
        show(2494,0,optimize(2494,0,4,9,s));
    cout<<"perturb a at fixed b=1,c=.0005959814,d=.9983794352 (display normalized to b-a=1)\n";
    for(real_t a:{0.L,1e-10L,1e-9L,1e-8L}){
        real_t h=2493*a/(1-a),c=.0005959814L/(1-a),d=.9983794352L/(1-a);
        show(2494,h,evaluate(2494,h,2494*(1-(d-c)),2494*c-d-h*(d-c)));
    }
    for(real_t h:{-0.999L,-0.99999L,-0.99999999L,-0.99999999999L})
        show(150,h,optimize(150,h,0.5,12,1.0001L));
}
