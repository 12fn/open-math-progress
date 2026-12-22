// Integer check of the certificate paths.txt for 9 <= n <= 119. Appendix A of the paper
// explains the rounding. Build and run with run.sh, or:
// g++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=all verify.cpp -o verify && ./verify <paths.txt
// All quantities are integers. Forces and directional derivatives use scale V.
// Angles are in radians with scale U. Temporary quotients use scale W.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#ifdef NDEBUG
#error Assertions are part of the verifier
#endif
using namespace std;
using Z = __int128_t;
using I = int64_t;
constexpr I U=I(1)<<59, W=I(1)<<46, V=I(1)<<32, P=1811004864519280710LL;
using Point=array<I,120>;
I narrow(Z x) { assert(-Z(INT64_MAX)<=x && x<=INT64_MAX); return I(x); }
I mul(I a,I b) {return narrow(Z(a)*b/U);}
// Sine and cosine of y/U on [0,1.6]. Horner with truncation toward zero.
void trig(I y,I& s,I& c){
    assert(0<=y && y<=8*U/5);
    I r=mul(y,y);
    s=c=U;
    for(I j=24;j>=2;j-=2){
        s=U-mul(s,r)/(j*(j+1));
        c=U-mul(c,r)/(j*(j-1));
    }
    s=mul(s,y);
}
// Return bounds for q/(scale * (s/U)^p) in units V.
// q is nonnegative. Add a unit before each new upper division.
I quotient(I q,I scale,I s,int p,int upper){
    assert(q>=0 && s>=U/1024);
    Z a=Z(q)*W/scale+upper;
    while(p-->0) { assert(a<(Z(1)<<68)); a=a*U/s+upper; }
    return narrow(a/(W/V)+upper);
}
struct Eval { I lo,hi,dl,dh,smin; };
Eval eval(I x){
    assert(0<x && x<2*P);
    bool rev=x>P;
    I s,c;
    trig((rev?2*P-x:x)/2,s,c);
    I l=s-64, r=s+64;
    assert(l>=U/1024 && r<=U+128 && c>=-64 && c<=U+64);
    // Factor B = 1/(4s^2) - 2s has either sign.
    I bl=quotient(1,4,r,2,0)-2*(r/(U/V)+1);
    I bh=quotient(1,4,l,2,1)-2*(l/(U/V));
    I cc=rev?-c:c;
    Z a=Z(cc)*bl,b=Z(cc)*bh, err=Z(64)*max(abs(bl),abs(bh));
    I lo=narrow((min(a,b)-err)/U-1), hi=narrow((max(a,b)+err)/U+1);
    I sl=mul(l,l), sh=mul(r,r)+1;
    I dl=-quotient(2*U-sl,8*U,l,3,1)-V+2*(sl/(U/V));
    I dh=-quotient(2*U-sh,8*U,r,3,0)-V+2*(sh/(U/V)+1);
    return {lo,hi,dl,dh,l};
}
struct Sum {
    Z f=0,d=0,e=0;
};
Z slope(const Eval& a,I delta,int weight){
    I v=weight>0?a.dl:-a.dh, w=weight>0?a.dh:-a.dl;
    Z low=min(Z(v)*delta,Z(w)*delta)-Z(32)*max(abs(v),abs(w));
    return abs(weight)*(low/U-1);
}
// Upper bound for one term of M/96 in the paper: (3/96) |delta|^4/s^6 from above, in units V.
I error4(I delta,I s){
    Z q=Z(abs(delta)+32)*W/s+1;
    assert(q<2*W);
    q=q*q/W+1;
    q=q*q/W+1;
    q=q*U/s+1;
    q=q*U/s+1;
    return narrow(q/(32*(W/V))+1);
}
// One list of weighted arguments of h for J_k, at both endpoints.
template<class Add>
void terms(int n,int k,const Point& a,const Point& b,Add add){
    add(a[k],b[k],2);
    for(int i=1;i<k;i++){
        int j=abs(k-2*i),sg=k>=2*i?1:-1;
        add((a[k]+sg*a[j])/2,(b[k]+sg*b[j])/2,2);
    }
    auto pairterm=[&](I x,I y){
        add(x,y,1); add(x-a[k],y-b[k],-1);
    };
    for(int j=1;k+2*j<n;j++){
        pairterm(a[k+j],b[k+j]);
        pairterm(a[k+2*j]-a[k+j]+a[k],b[k+2*j]-b[k+j]+b[k]);
    }
    if((n-k)%2==0) pairterm(a[(n+k)/2],b[(n+k)/2]);
}
int checks=0;
Z smallest=Z(1)<<100;
// One index k on one segment: endpoint values and the two cubic coefficients.
void segment(int n,int k,const Point& a,const Point& b,bool start){
    ++checks;
    Sum A,B;
    terms(n,k,a,b,[&](I x,I y,int w){
        Eval u=eval(x),v=eval(y);
        A.f+=Z(w)*(w>0?u.lo:u.hi);
        B.f+=Z(w)*(w>0?v.lo:v.hi);
        A.d+=slope(u,y-x,w);
        B.d+=slope(v,x-y,w);
        A.e+=abs(w)*Z(error4(y-x,min(u.smin,v.smin)));
    });
    if(start) A.f=0; // exact regular-polygon identity
    Z margin=min(3*A.f+A.d,3*B.f+B.d)-A.e;
    assert((start||A.f>0) && B.f>0 && margin>0);
    smallest=min({smallest,start?B.f:A.f,B.f,margin});
}
// Odd prefix sums for the exterior comparison. These constraints are
// linear, so checking the vertices suffices. At the regular vertex
// they hold with equality using the exact (unrounded) angles.
void prefixes(int n,const Point& m){
    for(int k=1;k<n;k++){
        Z total=0;
        for(int j=1;k+2*j-1<n;j++){
            total+=m[k+2*j-1]-m[k+2*j-2];
            assert(total>=m[k+j]-m[k]);
        }
    }
}
// The last segment, from the last vertex down to zero (all angles below 1 radian).
void tail(int n,const Point& a){
    assert(a[n-1]<U);
    for(int k=1;k<n;k++){
        Z value=0;
        terms(n,k,a,a,[&](I x,I,int w){
            assert(x>0 && x<=U);
            value+=w*Z(quotient(1,1,x,2,w<0));
        });
        assert(value>4*k*V+2*n*Z(a[k])*V/U+1);
    }
}
int main(){
    for(int n=9;n<120;n++){
        int id,count;
        assert(cin>>id>>count && id==n && 0<count && count<1000);
        Point a{},b{};
        for(int k=1;k<n;k++) a[k]=narrow(2*Z(P)*k/n);
        for(int i=0;i<count;i++){
            for(int k=1;k<n;k++){
                I m; assert(cin>>m && 0<m && m<7*(I(1)<<50));
                b[k]=m*512;
                assert(b[k]>b[k-1]+100 && b[k]<2*P-100);
            }
            prefixes(n,b);
            for(int k=1;k<n;k++) segment(n,k,a,b,i==0);
            a=b;
        }
        tail(n,a);
        cout<<"PASS n="<<n<<" cumulative checks="<<checks<<" min_units="<<narrow(smallest)<<endl;
    }
}
