// Rigorous dyadic lower and upper sums. See proof.md section 6.
#ifdef NDEBUG
#error checks must be enabled
#endif
#include <vector>
#include <cstdint>
#include <cassert>
#include <iostream>
using namespace std;
using I = uint64_t;
using W = __uint128_t;
constexpr I Q=I(1)<<48;
I down(W a) {assert((a>>48)<(W(1)<<64)); return a>>48;}
I up(W a) {return down(a+Q-1);}
struct B {I l,h;};
B readb() {
    B a;
    cin >> a.l >> a.h;
    assert(cin && a.l<=a.h && a.h<10*Q);
    return a;
}
B operator*(B a,B b){return {down(W(a.l)*b.l),up(W(a.h)*b.h)};}
B operator+(B a,B b){assert(a.h<10000*Q && b.h<10000*Q); return {a.l+b.l,a.h+b.h};}
B diff(B a,B b){assert(a.h>=b.l);return {a.l>b.h?a.l-b.h:0,a.h-b.l};}
struct Node {
    B weight, factor, inc;
    vector<I> kernel;
    Node(int m,bool lower) {
        weight=readb(); factor=readb(); inc=readb();
        B base=readb(), p={Q,Q};
        kernel.reserve(2*m);
        for(int j=0;j<2*m;j++){
            if(lower)p=p*base;
            kernel.push_back(lower?p.l:p.h);
            if(!lower)p=p*base;
        }
    }
    I eval(const vector<I>&v,bool lower) {
        B prev=factor;
        factor=factor*inc;
        assert(factor.h<2*Q);
        W total=0;
        for(size_t j=0;j<v.size();j++)total+=W(kernel[j])*v[j];
        return lower?down(W(down(total))*(weight*prev).l):up(W(up(total))*(weight*factor).h);
    }
};
int main(){
    int N,M,L; cin >> N >> M >> L;
    assert(cin && N>=4 && N<=8192 && N%4==0 && M>=1 && M<=4096 && L>=2 && L<=512 && L%2==0);
    int m=2*M;
    vector<B> rs(m+1),z(m+1),zs(m+1);
    for(int j=1;j<=m;j++){
        rs[j]=readb();
        if(j>M){z[j]=readb();zs[j]=readb();}
    }
    for(int a:{1,2,4,6}){
        int n=a*N/4;
        vector<B> g(n+1);
        for(auto &b:g)b=readb();
        vector<Node> low,high;
        for(int i=0;i<5*L/2;i++)low.emplace_back(M,true);
        for(int i=0;i<=5*L/2;i++)high.emplace_back(M,false);
        // r^s and z^s, initially s=0. r=0 is assigned CDF zero at the left edge.
        vector<B> power(m+1,{Q,Q}),zp(m+1,{Q,Q}),gain(m+1,{Q,Q});
        power[0]={0,0};
        for(int j=M+1;j<=m;j++)gain[j]={0,0};
        vector<I> lo(m),hi(m);
        W sl=0,sh=0;
        for(int i=1;i<=n;i++){
            B c[25];
            for(int k=1;k<=24;k++){
                I d=i+N*k;
                c[k]={I(W(i)*Q/d),I((W(i)*Q+d-1)/d)};
            }
            B lastold={0,0},lastnew={0,0};
            for(int j=1;j<=m;j++){
                B old=power[j],next=old*rs[j];
                power[j]=next;
                assert(next.h<4*Q);
                B left=diff(old,lastold),right=diff(next,lastnew);
                lastold=old; lastnew=next;
                if(j<=M){lo[j-1]=right.l;hi[j-1]=left.h;continue;}
                I lower=gain[j].l;
                zp[j]=zp[j]*zs[j];
                // tail after factoring z^24 bounded by z/(1-z) <= 1
                B h={0,Q};
                for(int k=24;k>=1;k--)h=(h+c[k])*z[j];
                h=(h+B{Q,Q})*zp[j];
                gain[j]={2*h.h<Q?Q-2*h.h:0,2*h.l<Q?Q-2*h.l:0};
                lo[j-1]=down(W(left.l)*lower);
                hi[j-1]=up(W(right.h)*gain[j-1].h);
            }
            W l=0,h=0;
            for(auto &x:low)l+=x.eval(lo,true);
            for(auto &x:high)h+=x.eval(hi,false);
            assert(l<=h && h<100*Q);
            sl+=down(l*g[i].l);
            sh+=up(h*g[i-1].h);
        }
        // 1e-10 tail allowance before rounding outward in millionths
        I lower=sl*1000000/(W(N)*Q), upper=(sh*1000000+W(N)*Q-1)/(W(N)*Q)+1;
        cout<<"theta="<<a<<"/4  "<<lower<<" < 10^6 W < "<<upper<<endl;
    }
    cin>>ws;assert(cin.eof());
}
