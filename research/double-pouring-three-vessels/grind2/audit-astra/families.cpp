// Check family rows from stdin independently of the original verifier.
// All matrix words are generated in forward chronological order.
// No enumeration of preimage segments by inverse edge iteration.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using ll=long long;
using big=__int128_t;
using Triple=array<int,3>;
struct Transform {
    array<Triple,3> mat={Triple{1,0,0},Triple{0,1,0},Triple{0,0,1}};
    Triple weight{1,0,0}; // x_initial = weight * current / 2^length
    void move(int i,int j){
        for(int t=0;t<3;t++){
            mat[j][t]-=mat[i][t]; mat[i][t]*=2;
        }
        weight[i]+=weight[j];
        for(int t=0;t<3;t++)if(i!=t)weight[t]*=2;
    }
};
using Row=array<int16_t,5>;
vector<Row> eqs[11];
long long words[11];
void generate(Transform m,int depth){
    words[depth]++;
    for(int t=0;t<3;t++){
        int i=(t+1)%3,j=(t+2)%3;
        int low=2*m.weight[t], high=m.weight[i]+m.weight[j];
        if(low>high)swap(low,high);
        // Any lower endpoint > 102 cannot work by 2a <= 510, nu>5.
        if(low>102)continue;
        auto delta=[&](int s){return m.mat[i][s]-m.mat[j][s];};
        int u=delta(0)-delta(2),v=delta(1)-delta(2),w=-delta(2);
        assert((v==0)==(low==high));
        if(!v)continue;
        int div=gcd(gcd(u,v),w)*(v<0?-1:1);
        u/=div;v/=div;w/=div;
        assert(max({abs(u),v,abs(w),high})<=(2<<depth));
        eqs[depth].push_back({short(low),short(high),short(u),short(v),short(w)});
    }
    if(depth==10)return;
    for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j){
        Transform z=m;z.move(i,j);generate(z,depth+1);
    }
}
int pos(ll x,int p){int a=int(x%p);return a<0?a+p:a;}
int inverse(int x,int p){
    int a=1,b=0,r=x,s=p;
    while(s){
        int q=r/s;
        r-=q*s;swap(r,s);
        a-=q*b;swap(a,b);
    }
    assert(r==1);return pos(a,p);
}
int ord(ll a){assert(a);return countr_zero((uint64_t)a);}
struct Test {
    int mode,L,R,a,p,d;
    set<pair<int,int>> forbidden;
    // Work in units of scale=10000. Compare the extremes from the four
    // corners (nu, 1/T), or restrict them by the late-doubling bounds.
    void exam(int k,int l,ll c,ll r,ll m,int period){
        ll T=1LL<<k,H=1LL<<l;
        ll f=T*c-m*d;
        ll rem=(T*r-m)%a;
        auto inside=[&](int u,int v,int w,int extension,bool tighten){
            big C=big(H)*(f*v-d*ll(w));
            big denom=big(v)*10000*d*a;
            big lower=0,upper=denom;
            big unit=1;
            if(tighten&&mode&&k<12&&v*m+w){
                int j=(mode==4?30:35)-l-k;
                int s=mode+ord(v*m+w)-ord(v);
                if(s+ord(v)<j&&s<k){
                    if(s<0)return false;
                    ll size=1<<s;
                    unit=1LL<<j;
                    lower=(m/size*size)*denom*unit-size*T*denom;
                    upper=(m/size*size+size)*denom*unit+size*T*denom;
                    // lower and upper are now in units of denom*T*unit.
                }
            }
            if(unit==1)upper*=T;
            big v0=C*L*T*unit,v1=C*R*T*unit;
            big shift=big(m*v+u)*(denom/v)*unit;
            big top=max(v0,v1)+shift,bot=min(v0,v1)+shift-extension*(denom/v)*unit;
            bool left=bot<=upper,right=top>=lower;
            if(period){
                assert(unit==1);
                big limit0=C*L*d+denom*c,limit1=C*R*d+denom*c;
                left|=min(limit0,limit1)<=denom*d;
                right|=max(limit0,limit1)>=0;
            }
            return left&&right;
        };
        bool refine=mode==5&&k<12;
        bool room=10000LL*a<R*T*H;
        if((2*rem-1)%a==0&&(refine?room:l==0))
            assert(!inside(1,2,1,0,refine&&l<11));
        if(!room||!inside(0,1,0,1,false))return;
        assert(l<=10);
        auto candidate=[&](int u,int v,int w){
            ll res=w-rem*v;
            if(res%a||!inside(u,v,w,0,true))return;
            int mod=v>>ord(v);
            ll z=res/a;
            if(gcd(z,ll(mod))>1)return;
            assert(mod>1);
            int inv=inverse(pos((z%mod)*(T%mod)*(H%mod),mod),mod);
            int x=pos(inv*ll(u),mod),b=x;
            int mult=inverse((1<<period)%mod,mod);
            do{
                forbidden.insert({mod,x});
                x=x*mult%mod;
            }while(x!=b);
        };
        if(H*T*R>=2LL*a*10000)candidate(-1,1,0);
        // Test each exact suffix length separately, endpoints kept at
        // denominator 2^(length+1) independently of l.
        for(int len=1;len<=l;len++){
            ll target=ll(2<<len)*a*10000;
            for(auto [lo,hi,u,v,w]:eqs[len]){
                if(ll(lo)*H*T*L>target)break;
                if(ll(hi)*H*T*R>=target)candidate(u,v,w);
            }
        }
    }
    void run(){
        assert(50000<=L&&L<R&&R<=56000&&a>=3&&a<=255&&a%2&&0<p&&p<d&&d<=4194304);
        ll beta=ll(a)*p%d, r0=-(ll(a)*p/d);
        assert(2*beta<=d&&20480*beta>ll(a)*d);
        int b=ord(d),first=max(mode?12:9,b),oddpart=d>>b;
        assert(b<=(mode?18:16));
        int period=1;
        while(period<=10&&(1LL<<period)%oddpart!=1%oddpart)period++;
        assert(period<=10);
        for(int k=0;k<first+period;k++)for(int flip=0;flip<2;flip++){
            ll c=flip?d-beta:beta,r=flip?1-r0:r0,T=1LL<<k;
            // From (9) and the other-pair test, |Tc-m| <= 102/H + 1.
            for(int l=0;l<12;l++){
                ll radius=(102>>l)+3;
                for(ll delta=-radius;delta<=radius;delta++){
                    ll m=T*c/d+delta;
                    if(k<first&&(m<0||m>=T))continue;
                    exam(k,l,c,r,m,k<first?0:period);
                }
            }
        }
        cout<<forbidden.size();
        for(auto [m,x]:forbidden)cout<<" "<<m<<" "<<x;
        cout<<"\n";
    }
};
int main(){
    Transform start;
    start.move(1,0);
    generate(start,1);
    ll count=1;
    for(int i=1;i<=10;i++){
        auto &e=eqs[i];
        assert(words[i]==count);count*=6;
        sort(e.begin(),e.end());e.erase(unique(e.begin(),e.end()),e.end());
        cerr<<"length "<<i<<" words "<<words[i]<<" projected records "<<e.size()<<endl;
    }
    int n=0;
    for(;;){
        Test s{};
        if(!(cin>>s.mode>>s.L>>s.R>>s.a>>s.p>>s.d))break;
        assert(s.mode==0||s.mode==4||s.mode==5);
        s.run();++n;
    }
    assert(cin.eof());cerr<<"regular family rows "<<n<<endl;
}
