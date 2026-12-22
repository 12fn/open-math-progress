// Integer fixed-point interval cover. Compile without NDEBUG.
#include <cassert>
#include <cmath>
#include <cstdio>
#include <algorithm>
using namespace std;
#ifdef NDEBUG
#error Assertions required
#endif
using Z=long long;
using W=__int128;
constexpr Z S=1000000000000LL, cap=4000000000000000000LL;
Z down(W n,Z d=S){
    assert(d>0);
    W q=n/d-(n%d<0);
    assert(-cap<=q && q<=cap);
    return Z(q);
}
struct I{
    Z l,h;
    I(Z n=0):l(n*S),h(n*S){} // small integer literals only
    I(Z lo,Z hi):l(lo),h(hi){assert(-cap<=l && l<=h && h<=cap);}
};
I pt(Z n){return I(n,n);}
I operator+(I a,I b){return I(a.l+b.l,a.h+b.h);}
I operator-(I a,I b){return I(a.l-b.h,a.h-b.l);}
I operator*(I a,I b){
    W x=W(a.l)*b.l, y=W(a.l)*b.h, z=W(a.h)*b.l, w=W(a.h)*b.h;
    return I(down(min({x,y,z,w})),-down(-max({x,y,z,w})));
}
I operator/(I a,I b){
    assert(b.l>0);
    return I(down(W(a.l)*S,a.l<0?b.l:b.h),-down(-W(a.h)*S,a.h<0?b.h:b.l));
}
Z isq(Z n){
    assert(n>=0);
    W v=W(n)*S;
    Z r=Z(sqrt(double(v)));
    assert(0<=r && r<cap);
    while(W(r)*r>v) --r;
    while(W(r+1)*(r+1)<=v) ++r;
    assert(W(r)*r<=v && v<W(r+1)*(r+1));
    return r;
}
I root(I a){return I(isq(a.l),isq(a.h)+1);}
I sq(I a){I q=a*a;return I(max(0LL,q.l),q.h);}
I cube(I a){return sq(a)*a;}
I absval(I a){return I(max({a.l,-a.h,0LL}),max(a.h,-a.l));}
Z mid(I a){return (a.l+a.h)/2;}
Z width(I a){return a.h-a.l;}
const I k=root(3);
struct Model{
    I a,r,b,c,g,h,v,V,D,W0,Wt,t;
    bool good=false;
    Model(I A,I T):t(T){
        a=k*A; r=root(1+sq(a));g=cube(r);
        b=r+t*(k-a-r);
        b.l=max(0LL,b.l);
        c=a+b;
        I j=root(1+sq(c)); h=cube(j);
        if((h-cube(b)).l<=0)return;
        v=a*sq(b)*(8-g)*h/(4*g*(h-cube(b)));
        v.l=max(0LL,v.l);
        I f=1+t*((k-a)/r-1); f.l=max(0LL,f.l);
        V=(1-t)*sq(f)/(sq(f)+f+1)*c*g/h*(c+k)*(j+4/(2+j))/4;
        D=v*b/h-a/4;
        W0=pt(S/4)+v/h; Wt=t*W0+V/g;
        good=true;
    }
};
// 1 stable, -1 impossible, 0 unresolved. The sign of X is
// tested with its strictly positive scale factor removed.
int test(I X,I signX,I Zeta){
    I Y=2+Zeta-X,B=2-Zeta,disc=sq(B)-4*X*Y;
    if(signX.l>0 && Y.l>0 && B.l>0 && disc.l>0)return 1;
    if(signX.h<0 || Y.h<0 || B.h<0 || disc.h<0)return -1;
    return 0;
}
template<class F> bool bracket(I &U,F f){
    Z l=U.l,h=U.h;
    if(f(pt(l)).h>0 || f(pt(h)).l<0)return false;
    Z lo=l,hi=h;
    for(int i=0;i<15;i++){
        Z m=(lo+hi)/2;
        if(f(pt(m)).h<=0)lo=m;else hi=m;
    }
    U.l=lo;hi=h;
    for(int i=0;i<15;i++){
        Z m=(lo+hi)/2;
        if(f(pt(m)).l>=0)hi=m;else lo=m;
    }
    U.h=hi;
    return true;
}
int band(const Model &M,bool N){
    auto [a,r,b,c,g,h,v,V,D,W0,Wt,t,good]=M;
    if(!good || Wt.l<=0)return 0;
    if(N){
        if((Wt-2*t).l<=0)return 0;
        I Q=t/Wt,R(9*S/10,13*S/10);
        if((R*r-a).l<=0)return 0;
        if(!bracket(R,[&](I x){
            I u=x*r,p=u-a,s=root(1+sq(p));
            return 1-1/cube(x)+Q*((D-2*p/cube(s)-v/sq(b+u))/u+W0/cube(x));
        }))return 0;
        I u=R*r,s=root(1+sq(u-a));
        I K=(D+2*a/cube(s)-v*b/cube(u+b))/u,L=6/(cube(s)*sq(s))-K;
        return test(Q*L,L,1+Q*K);
    }
    if((2*V-t*cube(a+pt(71*S/100))).l<=0 || (V-t*cube(a)).l<=0)return 0;
    I z(0,8*S/10);
    if((a*z).h>=S)z.h=S/2;
    if(!bracket(z,[&](I x){
        I f=1-a*x,T=root(sq(x)+sq(f));
        return cube(x)*(V+t*(2*f/cube(T)+v/sq(1+b*x)))-t;
    }))return 0;
    I T=root(sq(z)+sq(1-a*z)),K=2*a/cube(T)-v*b/cube(1+b*z);
    I L=6*z/(cube(T)*sq(T))-K;
    return test(sq(sq(z))*L,L,1+sq(sq(z))*K);
}
// For t >= .04, cover p=u-a >=0. Finite part uses root exclusion
// and the necessary stability inequalities. Tail handled analytically.
bool exclude(const Model &M,bool N,I p,int depth){
    I a=M.a,b=M.b,v=M.v,m=M.V/M.t,D=N?M.D:I(0),w=N?M.W0+m/M.g:I(1);
    I u=a+p,s=root(1+sq(p)),s3=cube(s),e=M.c+p;
    I H=(w*u+D-2*p/s3-v/sq(e))*sq(u)-m;
    if(H.l>0 || H.h<0)return true;
    if((2/s3+v/cube(e)-2*w).l>0)return true;
    if(u.l>S/100 && w.l>0){
        I K=(D+2*a/s3-v*b/cube(e))/(u*w);
        I X=6/w/s3/sq(s)-K;
        if(test(X,X,1+K)<0)return true;
    }
    if(depth==0)return false;
    return exclude(M,N,I(p.l,mid(p)),depth-1) && exclude(M,N,I(mid(p),p.h),depth-1);
}
int far(const Model &M,bool N){
    if(!M.good || M.c.l<S/2 || M.v.h>2*S || M.V.h>2*S || absval(M.D).h>2*S)return 0;
    return exclude(M,N,I(0,12*S),12)?-1:0;
}
I lower,upper;
int counts[3],nodes;
FILE* csv;
void cover(I A,I t,bool N,bool near){
    Model M(A,t);nodes++;
    int status=near?band(M,N):far(M,N);
    int aspect=near?25:1;
    if(!status && (width(A)>S/2048 || aspect*width(t)>S/2048)){
        if(width(A)<=aspect*width(t)){
            cover(A,I(t.l,mid(t)),N,near);cover(A,I(mid(t),t.h),N,near);
        }else{
            cover(I(A.l,mid(A)),t,N,near);cover(I(mid(A),A.h),t,N,near);
        }
        return;
    }
    if(status==1 && A.l<S/8 && t.l<11*S/1000 && t.h>S/10000)
        assert(M.v.h<S && M.V.l>t.h);
    ++counts[1+status];
    if(status>=0){
        I area=k*pt(width(A))*pt(width(t))*absval(k-M.a-M.r);
        upper=upper+area;
        if(status>0)lower=lower+area;
        fprintf(csv,"%d,%d,%lld,%lld,%lld,%lld\n",N,status,A.l,A.h,t.l,t.h);
    }
}
void show(const char* label,I a){
    printf(" %s [%lld,%lld] / 10^12\n",label,a.l,a.h);
}
int main(){
    csv=fopen("cover.csv","w");assert(csv);
    fprintf(csv,"newton,stable,A0,A1,t0,t1\n");
    I total;
    const int n=512;
    for(int i=0;i<4096;i++){
        I a=k*I(i*S/4096,(i+1)*S/4096);
        total=total+k*absval(k-a-root(1+sq(a)))/4096;
    }
    show("total",total);
    for(bool N:{true,false}){
        lower=upper=0;nodes=0;fill(counts,counts+3,0);
        for(int i=0;i<n;i++){
            I A(i*S/n,(i+1)*S/n);
            cover(A,I(0,S/25),N,true);
            cover(A,I(S/25,S),N,false);
        }
        printf("%s %d nodes, leaves excluded %d undecided %d stable %d\n",N?"Newton":"Printed",nodes,counts[0],counts[1],counts[2]);
        I area(lower.l,upper.h);
        show("area",area);show("percent",100*area/total);
    }
    assert(!fclose(csv));
}
