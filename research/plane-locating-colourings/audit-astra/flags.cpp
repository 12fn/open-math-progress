// Check both general-position conditions for a full-size sample at q>2^40.
// Work with chords. On each one, all intersections with disjoint chords
// must be distinct. Test infinity too.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
using Z=uint64_t;
using Wide=__uint128_t;
constexpr Z q=1099511627791ULL;
Z mul(Z x,Z y){return Wide(x)*y%q;}
Z sub(Z x,Z y){return x>=y?x-y:x+q-y;}
Z inv(Z x){
    Z z=1;
    for(Z r=q-2,b=x;r;r>>=1,b=mul(b,b)) if(r&1) z=mul(z,b);
    assert(mul(z,x)==1);
    return z;
}
struct Point{Z x,y;};
struct Line{int i,j;Z m,b;};
bool check(const vector<Point>& P){
    int t=P.size();
    vector<Line> chords;
    for(int i=0;i<t;i++)for(int j=0;j<i;j++){
        if(P[i].x==P[j].x)return false;
        Z slope=mul(sub(P[i].y,P[j].y),inv(sub(P[i].x,P[j].x)));
        Z b=sub(P[i].y,mul(slope,P[i].x));
        for(int a=0;a<t;a++)if(a!=i && a!=j && sub(P[a].y,mul(slope,P[a].x))==b)return false;
        chords.push_back({i,j,slope,b});
    }
    long long meets=0;
    for(auto L:chords){
        vector<Z> numer,denom,prefix;
        Z z=1;
        int parallel=0;
        for(auto R:chords){
            if(R.i==L.i || R.j==L.i || R.i==L.j || R.j==L.j)continue;
            ++meets;
            if(R.m==L.m){if(++parallel==2)return false;continue;}
            Z d=sub(L.m,R.m);
            prefix.push_back(z);
            z=mul(z,d);
            denom.push_back(d);
            numer.push_back(sub(R.b,L.b));
        }
        // Batch-invert nonzero denominators to recover x-coordinates.
        z=inv(z);
        for(int i=int(numer.size())-1;i>=0;i--){
            numer[i]=mul(numer[i],mul(prefix[i],z));
            z=mul(z,denom[i]);
        }
        assert(z==1);
        sort(numer.begin(),numer.end());
        if(adjacent_find(numer.begin(),numer.end())!=numer.end())return false;
    }
    assert(meets==1LL*t*(t-1)*(t-2)*(t-3)/4);
    cout<<meets<<" ordered disjoint chord pairs verified"<<endl;
    return true;
}
int main(){
    for(Z j=2;j*j<=q;j++)assert(q%j);
    Wide n=Wide(q)*q+q+1;
    int u=0,m=0;
    while((Wide(1)<<m)<n)m++;
    while(2*u*u<m)u++;
    int t=m+2*u+9;
    mt19937_64 draw(453983);
    uniform_int_distribution<Z> choose(0,q-1);
    cout<<"prime q="<<q<<" ceil(L)="<<m<<" u="<<u<<" t="<<t<<endl;
    for(int trial=1;trial<=5;trial++){
        vector<Point> centers,axes;
        for(int i=0;i<t;i++){
            Z x=choose(draw),y=choose(draw),a=choose(draw);
            centers.push_back({x,y});
            axes.push_back({a,sub(mul(x,a),y)}); // y=a*x-b, dual point (a,b)
        }
        if(check(centers) && check(axes)){
            cout<<"general position on both sides at trial "<<trial<<endl;
            return 0;
        }
    }
    return 1;
}
