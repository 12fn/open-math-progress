// Enumerate preimages geometrically. There are no forward matrices, updated
// tie coefficients, witness files or stored exclusions in this program.
#include <algorithm>
#include <array>
#include <cassert>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <set>
using namespace std;
using I=int64_t;
struct Point {
    int x,y;
    // Denominator change h -> 2h. Half of one post-pour vessel
    // moves back to the post-pour donor.
    array<Point,6> lifts(int h) const {
        return {{{x,2*y+x},{x,2*y},{2*x,y},{2*x+y,y},
                 {h+x-y,2*y},{2*x,h-x+y}}};
    }
};
using Row=array<int,6>; // suffix length, endpoint x's, coefficients of x,y,n (rhs)
set<Row> power;
set<array<int,3>> dyadic;
bool full;
long long counts[16];
void trace(Point A,Point B,int h,int s){
    // The sum of the first two numerators never decreases. For our
    // queries the necessary lower endpoint after the last lift is <=409.
    if(min(A.x+A.y,B.x+B.y)>409)return;
    // Last lift undoes the specified reversal. Take the cross product.
    int x=A.x*2+A.y,X=B.x*2+B.y;
    if(x>X)swap(x,X),swap(A,B);
    if(X>x && x<=409){
        int u=A.y-B.y,v=X-x;
        I w0=I(A.y)*X-I(B.y)*x;
        assert(w0%(2*h)==0);
        int w=w0/(2*h);
        int d=gcd(gcd(u,v),w);u/=d;v/=d;w/=d;
        Row r={s,x,X,u,v,w};
        // Full bank to length 11 if requested, shorter default for concrete checks.
        if(full ? s<=11&&x<=204 : (s<=8&&x<=204)||(s<=10&&x<=102)){
            if(fwrite(r.data(),sizeof(r),1,stdout)!=1)abort();
            counts[s]++;
        }
        if(!x && s<=10 && u<0 && -u<v && has_single_bit(unsigned(v)))
            dyadic.insert({s,-u,v});
        // At k<f in a power case (e=11 or 12) we have
        // e-k = ord2(v)-ord2(w), x <= 2^(e-k)/10.
        if(w){
            int t=countr_zero(unsigned(v))-countr_zero(unsigned(w));
            if(t>=3 && t<=12 && x*10<=(1<<t))power.insert(r);
        }
    }
    if(s==15||min(A.x+A.y,B.x+B.y)>409)return;
    // If an endpoint is the origin, the only branches preserving it
    // are those on which its coordinates remain zero. In that case w=0.
    // Other branches are still traversed when small enough.
    if(s>=(full?11:10)&&A.x+A.y==0&&B.x+B.y>409)return;
    auto a=A.lifts(h),b=B.lifts(h);
    for(int i=0;i<6;i++)trace(a[i],b[i],2*h,s+1);
}
int main(int argc,char**){
    full=argc>1;
    static_assert(sizeof(Row)==24);
    trace({2,0},{0,1},2,1);trace({0,2},{1,0},2,1);trace({0,0},{1,1},2,1);
    for(auto r:power)if(fwrite(r.data(),sizeof(r),1,stdout)!=1)abort();
    if(fflush(stdout))abort();
    for(int s=1;s<=(full?11:10);s++)fprintf(stderr,"s=%d regular %lld\n",s,counts[s]);
    fprintf(stderr,"power %zu, origin dyadics %zu\n",power.size(),dyadic.size());
}
