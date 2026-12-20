// Independent inverse-segment calculation for valuations 11 and 12.
// The search used forward words. See also grind2/audit-astra2/pull.cpp.
#include <array>
#include <algorithm>
#include <bit>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
using namespace std;
using V=array<int,3>;
using L=long long;
using Z=__int128;
#ifndef EXPONENT
#define EXPONENT 11
#endif
constexpr int e=EXPONENT, a=1<<(e-2);
static_assert(e==11||e==12);
set<array<int,5>> tests;
set<array<int,3>> ratios;
int val(int n){return countr_zero(unsigned(n));}

void walk(int s, V p,V q,V f){
    int i=2*p[0]+p[1], j=2*q[0]+q[1];
    int low=min(i,j), high=max(i,j);
    if(i!=j && (s<=e-2 || 5*low<=2*a)){
        int u=f[0]-f[2],v=2*f[1]-f[0]-f[2],w=-f[2];
        if(!v)throw runtime_error("vertical");
        if(s<=e-2 && !w && -u*v>0 && abs(u)<abs(v)){
            int g=gcd(u,v);
            if(has_single_bit(unsigned(abs(v)/g)))ratios.insert({s,abs(u)/g,abs(v)/g});
        }
        if(w){
            int k=e+val(w)-val(v);
            if(k>=0 && k<=e-4 && k+s>=e && (5*low<<k)<=2*a){
                int g=gcd(gcd(u,v),w)*(v>0?1:-1);
                for(int l=s;l<=e+3;++l){
                    if((5LL*low<<(k+l-s))>2*a)break;
                    if((28LL*high<<(k+l-s))<10*a)continue;
                    tests.insert({k,l,u/g,v/g,w/g});
                }
            }
        }
    }
    if(s==e+3 || (s>=e-2 && 5*min(p[0],q[0])>a))return;
    for(int x=0;x<3;x++)for(int y=0;y<3;y++)if(x!=y){
        V b,c,h=f;
        for(int z=0;z<3;z++){
            b[z]=2*p[z]+((z==y)-(z==x))*p[x];
            c[z]=2*q[z]+((z==y)-(z==x))*q[x];
        }
        h[x]=2*f[x]-f[y];
        walk(s+1,b,c,h);
    }
}
bool valid(int C,int r){
    for(auto [k,l,u,v,w]:tests){
        int T=1<<k,R=(T<<l)/a;
        for(int sign:{-1,1}){
            if((4LL*a*w-sign*L(r)*T*v)%(a*(v&-v)))continue;
            int c=sign==1?C:(5*a)-C;
            for(int m=0;m<T;m++){
                // (3) in units (25*a)*v. Allow 2^-20 on T theta at both ends.
                L b=L((5*a))*(L(m)*v+u)*5;
                L d=R*((L(c)*T-L(m)*(5*a))*v-L(5*a)*w);
                L lo=b+min(25*d,28*d),hi=b+max(25*d,28*d);
                L scale=L(25*a)*v;
                if(Z(lo-L(T)*scale)*(1<<20)<=scale && Z(hi)*(1<<20)>=-scale)
                    return false;
            }
        }
    }
    return true;
}
int main(){
    for(int i=0;i<3;i++){
        V p{},q{1,1,1},f{};
        p[i]=2;q[i]=0;f[(i+1)%3]=1;f[(i+2)%3]=-1;
        walk(1,p,q,f);
    }
    for(auto [s,u,v]:ratios)cout<<"D "<<s<<" "<<u<<" "<<v<<"\n";
    int C,r;
    while(cin>>C>>r)cout<<"R "<<C<<" "<<r<<" "<<valid(C,r)<<"\n";
}
