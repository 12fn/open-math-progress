// Forward suffix test for the mixed first entries in proof.md.
#define BANDS
#include "check.cpp"
constexpr I infinity=1LL<<45, scale=1LL<<40, tol=65536;
struct Witness {
    int p,D,r,c,d;
    bool high() const {return p!=7;}
    // Compare (h + (nu - 5) B)/A with [0,length].
    bool outside(Z h,Z B,Z A,I length) const {
        if(high()){
            Z l=10*h+min(5*B,6*B),u=10*h+max(5*B,6*B);
            return l>10*length*A || u<0 || (B!=0 && (l==10*length*A || u==0));
        }
        return (h-length*A)*scale+min(Z(0),B)>A*(scale/tol)
            || h*scale+max(Z(0),B)<-A*(scale/tol);
    }
    set<pair<int,int>> blocked;
    // The line after a possible change of label is u x + v y = w n.
    void test(I t,int H,I m,int u,int v,int w){
        I z=(t*r-D*m)*v-D*w;
        if(z%p)return;
        I P=infinity;
        if(z){
            if(z%(v&-v))return;
            P=(z&-z)/(v&-v);
        }
        I L=m/P*P;
        Z A=Z(v)*p*d, B=(Z(t*c-m*d)*v-Z(w)*d)*t*H;
        // T theta = m + u/v + B nu / A.
        Z h=(Z(m-L)*v+u)*p*d+5*B;
        if(outside(h,B,A,P))return;
        int mod0=odd(v);
        if(gcd(z/p,I(mod0))!=1)return;
        int b=mod(-Z(D)*u*inverse(mod(Z(z/p)*t*H,mod0),mod0),mod0);
        if(gcd(b,mod0)==1){
            blocked.emplace(mod0,b);
        }
    }
    void run(){
        for(I t=1;t<(1<<21);t*=2)for(int H=1;t*H<(1<<21);H*=2){
            if(28*t*H<5*p)continue;
            int l=countr_zero(unsigned(H));
            I bound=5*t*H>=2*p?2*t+2:40*t;
            // Pair tie, then the two small-entry events with w=0
            // in the label being tested.
            for(I m=0;m<=bound;m++){
                test(t,H,m,1,2,1);
                for(int flip:{0,1}){
                    I center=m+flip,z=t*r-D*center,P=z?(z&-z):infinity;
                    I L=m/P*P;
                    Z B=Z(t*c-center*d)*t*H;
                    Z A=p*d,h=5*B+Z(center-L)*A;
                    if(outside(h+A,B,A,P+2))continue;
                    if(28*t*H>10*p)test(t,H,m,flip?2:-1,1,flip);
                    if(l>8){
                        cerr<<"large H "<<p<<" "<<t<<" "<<H<<" "<<center<<" "<<flip<<"\n";
                        throw runtime_error("unresolved large H");
                    }
                    for(int s=1;s<=l;s++)for(auto [i,j,u,v,w]:bank[s]){
                        if(Z(i)*(high()?55:50)*t*(H>>s)>20*p)break;
                        if(w||u>=0||u<=-v||p%odd(v))continue;
                        if(Z(j)*t*(H>>s)*(high()?56*scale:50*scale+10)<Z(20*p)*scale)continue;
                        test(t,H,m,flip?v-u:u,v,flip?v:0);
                    }
                }
            }
            if(5*t>2*p||l>8)continue;
            for(int s=1;s<=l;s++)for(auto [i,j,u,v,w]:bank[s]){
                if(Z(i)*(high()?55:50)*t*(H>>s)>20*p)break;
                if(!w||Z(j)*t*(H>>s)*(high()?56*scale:50*scale+10)<Z(20*p)*scale)continue;
                // Check upper bound x in the high band and n-x in the low band.
                Z lo=Z(w)*t*H*5-u*p,hi=Z(v-w)*t*H*5+(u-v)*p;
                if(high()){
                    Z left=Z(w)*t*H;
                    if(max(left*55,left*56)<10*u*p||min(left*55,left*56)>10*(u+v)*p)continue;
                } else if(lo*scale+max(0,w)*t*H<0||hi*scale+max(0,v-w)*t*H<0)continue;
                for(I m=0;m<=bound;m++){
                    test(t,H,m,u,v,w);
                    test(t,H,m,v-u,v,v-w);
                }
            }
        }
        cout<<p;
        for(auto [h,b]:blocked)cout<<" "<<h<<" "<<b;
        cout<<endl;
    }
};
int main(){
    try{
        prepare();
        Witness a;
        while(cin>>a.p>>a.D>>a.r>>a.c>>a.d){
            require((a.p==3||a.p==5||a.p==7) && (a.D==4||a.D==8||a.D==16) && a.r>0 && a.r<=17 &&
                    a.c>0 && a.c<a.d && a.d<=61,"mixed row bounds");
            a.blocked.clear();
            a.run();
        }
    }catch(const exception& e){cerr<<"Rejected: "<<e.what()<<"\n";return 1;}
}
