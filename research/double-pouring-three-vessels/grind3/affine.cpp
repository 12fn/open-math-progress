// Additional rows for the last affine families at valuations eleven and twelve.
#define BANDS
#include "check.cpp"
#ifndef EXPONENT
#define EXPONENT 11
#endif
int main(){
    static_assert(EXPONENT==11||EXPONENT==12);
    prepare();
    int A;
    while(cin>>A){
        Row x{};
        x.valuation=EXPONENT;
        x.target=A;
        x.uniform=(A!=0);
        int a,u,c,p;
        if(!(cin>>a>>u>>c>>p))return 2;
        cout<<A<<" "<<a<<" "<<u<<" "<<c<<" "<<p;
        try{
            require(a%2&&a>=3&&a<=511,"size");
            x.a=a;
            if(!A){
                require(a>=7&&0<=p&&p<=19,"power");
                x.d=a<<p;x.c=c;x.r=u;
                require(c>0&&2LL*c<=x.d&&c%a&&0<=u&&u<a,"slope");
            }else{
                require(((20<=A&&A<=22)||(EXPONENT==12&&A==5446))&&p==0&&u>0&&u<c&&c<=1<<22,"periodic");
                x.c=a*u%c;x.r=mod(-a*u/c,a);x.d=c;
                require(x.c>0&&2*x.c<=c&&countr_zero(unsigned(c))<=20,"start");
                x.period=1;
                while(x.period<=10&&((1<<x.period)-1)%odd(c))x.period++;
                require(x.period<=10,"period");
            }
            for(int k=0;k<(A?20+x.period:43);k++)for(int l=0;l<=12;l++){
                x.phase(k,l,x.c,x.r,A&&k>=20);
                x.phase(k,l,x.d-x.c,1-x.r,A&&k>=20);
            }
            for(auto [h,b]:x.banned)cout<<" "<<h<<" "<<b;
            cout<<"\n";
        }catch(const exception& e){cout<<" 1 0\n";}
    }
}
