// Inclusion arithmetic. Endpoints are integer multiples of 2^-48.
// Compile with assertions enabled. No calls to libm.
#pragma once
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
using std::min;
using std::max;
using Z = int64_t;
using W = __int128;
constexpr Z unit = Z(1)<<48;
Z checked(W x){
    assert(INT64_MIN < x && x <= INT64_MAX);
    return Z(x);
}
struct I {
    Z l, h;
    I(Z n=0): l(checked(W(n)*unit)), h(l) {}
    I(W a,W b): l(checked(a)), h(checked(b)) {assert(a<=b);}
    I up() const {return I(h,h);}
    I low() const {return I(l,l);}
};
I hull(I a,I b){return {min(a.l,b.l),max(a.h,b.h)};}
I mx(I a,I b){return {max(a.l,b.l),max(a.h,b.h)};}
I mn(I a,I b){return {min(a.l,b.l),min(a.h,b.h)};}
I operator+(I a,I b){return {W(a.l)+b.l,W(a.h)+b.h};}
I operator-(I a){return {-a.h,-a.l};}
I operator-(I a,I b){return a+(-b);}
I ab(I a){return mx(a,-a).l<0 ? I(0,max(-a.l,a.h)) : mx(a,-a);}
I operator*(I a,I b){
    W z[]={W(a.l)*b.l,W(a.l)*b.h,W(a.h)*b.l,W(a.h)*b.h};
    auto p=std::minmax_element(z,z+4);
    return {*p.first>>48, -((-*p.second)>>48)}; // arithmetic shifts in C++20
}
I sq(I a){return ab(a)*ab(a);}
W down(W a,Z b){return a/b-(a%b<0);}
I operator/(I a,I b){
    assert(b.l>0);
    return {down(W(a.l)*unit,a.l<0?b.l:b.h),-down(-W(a.h)*unit,a.h<0?b.h:b.l)};
}
I power(I a,int n){
    assert(n>=0);
    I res=1;
    while(n) {
        if(n&1) res=res*a;
        n/=2;
        if(n) a=sq(a);
    }
    return res;
}
I root(I a){
    assert(a.l>=0);
    auto floorRoot=[](Z x){
        Z l=0,r=256*unit;
        while(r-l>1){
            Z m=(l+r)/2;
            if(W(m)*m<=W(x)*unit) l=m; else r=m;
        }
        return l;
    };
    return {floorRoot(a.l),floorRoot(a.h)+1};
}
// Degree 12 Taylor polynomial at x/1024. For |x/1024|<=1/4,
// remainder <= 2/(4^13 * 13!) < 2^-48.
I ex(I x){
    assert(ab(x).h<=256*unit);
    I y=x/1024, z=1;
    for(int j=12;j>0;--j) z=1+y*z/j;
    return power(z+I(-1,1),1024);
}
// (z-log(1+z))/z^2, continued at 0. Use log(1+z)=2 atanh(z/(2+z)).
I loss(I z){
    I w=z/(2+z);
    assert(ab(w).h<=unit/2);
    I r=hull(0,2); // after factoring w^48 the residual is bounded by 2
    for(int j=23;j>=0;--j) r=I(1)/(3+2*j)+sq(w)*r;
    return 1/(2+z)-2*w*r/sq(2+z);
}
