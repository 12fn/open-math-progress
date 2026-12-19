// Exact-length inverse words. Propagate a full tie row independently of both endpoints.
// The same traversal also computes the early reversal sets for Sections 12-18.
#include <bits/stdc++.h>
using namespace std;
using I=long long;
using Z=__int128;
using V=array<int,3>;
using Rec=array<int,5>;
vector<Rec> bank[11];
set<int> bad[11][28];
set<pair<int,int>> dyadic[9];
I nodes[16],tested[16];
bool deep;
int mod(I x,int n){int t=x%n; return t<0?t+n:t;}
int v2(I x){assert(x);return __builtin_ctzll(x);}

void early(int s,int lo,int hi,int u,int v,int w){
 for(int e=6;e<=10;e++){
    int a=1<<(e-2),depth=2*e-5;
    if(s>depth || 5*lo>2*a)continue;
    for(int k=max({0,e-s,e-v2(v)}); k<min(e-2,7);k++){
        int T=1<<k;
        if(5*lo*T>2*a)break;
        for(int l=s;l<=depth;l++){
            I R=(T<<l)/a;
            if(5*lo*R>(2<<s) || 28*hi*R<(10<<s)) continue;
            for(int C:{3,7,13,27}){
                if((e==6&&C!=3)||(e<10&&C>7)||(e==10&&C==3))continue;
                bool both=k==6&&C==27;
                if(e!=6&&!both){
                    // Scale y/x - Tc*n/x by 25*a*v.
                    I A=R*(5LL*a*w-I(T)*C*v);
                    I low=min(A*25,A*28)-25LL*a*u, high=max(A*25,A*28)-25LL*a*u;
                    if(1000*low>25LL*a*v || high < -25LL*a*v*T)continue;
                }
                int m=a*(v&-v);
                for(int r=1;r<a;r+=2){
                    I lhs=4LL*a*w, rhs=I(v)*T*r;
                    if((lhs-rhs)%m==0 || (both&&(lhs+rhs)%m==0)) bad[e][C].insert(r);
                }
            }
        }
    }
 }
}
// p and q are endpoints at denominator 2^s. f.composition=0 on the full tie.
void walk(int s,V p,V q,V f){
    ++nodes[s];
    int x=2*p[0]+p[1], X=2*q[0]+q[1];
    int lo=min(x,X), hi=max(x,X);
    if(x!=X&&(s<=8||lo<=102)){
        int u=f[0]-f[2], v=2*f[1]-f[0]-f[2], w=-f[2];
        assert(v);
        int g=(v>0?1:-1)*gcd(u,gcd(v,w));
        u/=g;v/=g;w/=g;
        assert(I(x)*u+I(p[1])*v==(2LL<<s)*w&&I(X)*u+I(q[1])*v==(2LL<<s)*w);
        assert(v>0&&v<(2<<s));
        ++tested[s];
        if(s<=8&&!w&&-u>0&&-u<v&&has_single_bit(unsigned(v)))dyadic[s].emplace(-u,v);
        if(s<=10&&lo<=102)bank[s].push_back({lo,hi,u,v,w});
        if(deep&&lo<=102)early(s,lo,hi,u,v,w);
    }
    if(s==(deep?15:10)||(s>=8&&min(p[0],q[0])>51))return;
    for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j){
        V h=f,b=p,c=q;
        h[i]=2*f[i]-f[j];
        for(int a=0;a<3;a++){
            b[a]=2*p[a]+((a==j)-(a==i))*p[i];
            c[a]=2*q[a]+((a==j)-(a==i))*q[i];
        }
        walk(s+1,b,c,h);
    }
}

int inv(int a,int m){
    if(a==1)return 1;
    int x=0,y=1,b=m;
    while(a){int r=b/a; b-=r*a;x-=r*y;swap(a,b);swap(x,y);}
    assert(b==1);
    return mod(x,m);
}
struct Row {
    int e,L,J,a,p,d;
    set<pair<int,int>> result;
    void derive(){
        assert(a>=3&&a<=255&&a%2&&L>=50000&&J<=56000&&L<J);
        if(p==0){assert(!d);return;}
        assert(0<p&&p<d&&d<=4194304);
        int c=a*p%d;
        assert(c>0&&c*2<=d&&20480LL*c>a*d);
        int refine[]={-1,0,0,0,11,11,15,15,15,17,18};
        int minM[]={12,0,0,0,30,35,36,37,38,44,45};
        int K=max({v2(d),9,refine[e]+1});
        int P=1;
        while(((1LL<<P)-1)%(d>>v2(d))) {P++;assert(P<=10);}
        assert(K<=(!e?16:e==10?19:18));
        for(int side:{0,1})for(int k=0;k<K+P;k++){
            I T=1LL<<k,C=side?d-c:c,R=side?1+a*p/d:-(a*p/d);
            bool periodic=k>=K;
            // Work in units a*d*10000*T for theta. m=floor(Tc)+offset.
            I unit=10000LL*a*d;
            I f=T*C/d;
            for(int l=0;l<=11;l++){
                I H=1<<l;
                bool exceeds=a*10000LL>=T*H*J;
                bool pairRef=e>=5&&k<=refine[e];
                if(exceeds&&(l||pairRef))continue;
                int reach=(2*a)/(5*H)+3;
                for(I m=f-reach;m<=f+reach;m++){
                    if(!periodic&&(m<0||m>=T))continue;
                    I delta=T*C-d*m;
                    I r=T*R-m;
                    auto hits=[&](I u1,I u2,I v,I w,bool allowLate){
                        I diff=delta*v-w*d;
                        Z minD=Z(diff)*H*(diff<0?J:L),maxD=Z(diff)*H*(diff<0?L:J);
                        Z bot=minD*T+Z(v*m+u1)*unit, top=maxD*T+Z(v*m+u2)*unit;
                        Z denom=Z(unit)*v*T;
                        if(periodic){
                            bot=min(bot,(minD+Z(C)*v*(10000*a))*T);
                            top=max(top,(maxD+Z(C)*v*(10000*a))*T);
                        }
                        if(bot>denom||top<0)return false;
                        if(allowLate&&k<=refine[e]&&v*m+w){
                            int t=e+v2(v*m+w),s=t-v2(v),j=minM[e]-k-l;
                            if(t<j&&s<k){
                                if(s<0)return false;
                                I width=1<<s, low=m-m%width;
                                Z err=denom*width;
                                if((Z(low)*unit*v-top)*(1LL<<j)>err ||
                                   (bot-Z(low+width)*unit*v)*(1LL<<j)>err)return false;
                            }
                        }
                        return true;
                    };
                    if((l==0||pairRef)&&(2*r-1)%a==0)
                        assert(!hits(1,1,2,1,pairRef&&l<11));
                    if(exceeds||!hits(-1,0,1,0,false))continue;
                    assert(l<11);
                    auto include=[&](int u,int v,int w){
                        I num=w-v*r;
                        if(num%a||!hits(u,u,v,w,true))return;
                        int h=v>>v2(v);
                        if(gcd(num/a,I(h))!=1)return;
                        assert(h>1);
                        int coeff=mod((num/a)%h*(T*H%h),h);
                        int val=mod(I(u)*inv(coeff,h),h);
                        int move=periodic?inv((1<<P)%h,h):1;
                        int b=val;
                        do{result.emplace(h,b);b=b*move%h;}while(b!=val);
                    };
                    if(T*H*J>=20000*a)include(-1,1,0);
                    // Bank entries use their actual length s, so their
                    // endpoints need a factor of 2^(l-s) to use (10).
                    for(int s=1;s<=l;s++){
                        I mul=T*(H>>s);
                        for(auto [i,j,u,v,w]:bank[s]){
                            if(i*mul*L>20000*a)break;
                            if(j*mul*J>=20000*a)include(u,v,w);
                        }
                    }
                }
            }
        }
    }
};
int main(int argc,char**){
    deep=argc>1;
    for(int i=0;i<3;i++){
        V p={},q={1,1,1},f={};
        p[i]=2;q[i]=0;f[(i+1)%3]=1;f[(i+2)%3]=-1;
        walk(1,p,q,f);
    }
    for(int s=1;s<=(deep?15:10);s++){
        if(s<=10){
            auto &b=bank[s];sort(b.begin(),b.end());b.erase(unique(b.begin(),b.end()),b.end());
        }
        cerr<<"s "<<s<<" visited "<<nodes[s]<<" projected "<<tested[s]<<" distinct bank "<<(s<=10?bank[s].size():0)<<"\n";
    }
    if(deep){
        for(int e=6;e<=10;e++)for(int C:{3,7,13,27})if(bad[e][C].size()){
            cout<<e<<" "<<C;
            for(int i:bad[e][C])cout<<" "<<i;
            cout<<'\n';
        }
        ofstream out("ratios.dat");
        for(int s=1;s<=8;s++)for(auto [u,v]:dyadic[s]){
            assert(v<=(1<<(s-1)));out<<s<<" "<<u<<" "<<v<<"\n";
        }
        return 0;
    }
    int n=0;Row t;
    while(cin>>t.e>>t.L>>t.J>>t.a>>t.p>>t.d){
        t.result.clear();t.derive();++n;
        cout<<t.e<<" "<<t.L<<" "<<t.J<<" "<<t.a<<" "<<t.p<<" "<<t.d;
        for(auto [h,b]:t.result)cout<<" "<<h<<" "<<b;
        cout<<'\n';
        if(n%1000==0)cerr<<n<<" rows\n";
    }
    assert(n==7124);
}
