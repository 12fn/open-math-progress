// Independent forward transport. Store total arrivals, with no symmetry reduction.
// Run one job. Usage: ./rows > rows.tsv
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <random>
#include <set>
using namespace std;
using I = int64_t;
void simulate(I mass) {
    assert(mass>=1 && mass<=(1LL<<27));
    const long double L=cbrtl(mass), S=L*L;
    const int l=roundl(L);
    const bool sample=(l>=16 && l%8==0 && I(l)*l*l==mass);
    I profile[5][4]={};
    int ts[]={1,2,4,8,9}, zs[]={0,1,2,4};
    vector<int> a(1,mass), b;
    int left=0, r=0, prev=0, last=-1, width=0;
    I T=0, settled=0, first=0, second=0, upper=mass+1, early=0, far=0;
    while(!a.empty()) {
        int n=a.size();
        assert(left+n==1 && n<100000 && r<1000000);
        width=max(width,n);
        int center=a[n/2]/2;
        if(r%2==0) {
            if(r) assert(prev==center);
            upper=min(upper,I(r)+2*center);
        } else assert(prev>center);
        prev=center;
        if(sample) for(int i=0;i<5;i++) if(8*r==ts[i]*l*l)
            for(int j=0;j<4;j++) {
                int z=zs[j]*l/2;
                if(z<=-left) profile[i][j]=a[(z-left)/2]/2;
            }
        b.assign(n+1,0);
        I rowwork=0, tail=0;
        for(int i=0;i<n;i++){
            I d=left+2*i;
            int x=a[i], q=x/2;
            assert(x==a[n-1-i] && x>=0 && abs(d)<=r);
            if(d>=2) assert(a[i-1]/2 >= q+(q>0));
            if(x%2){
                settled++; first+=r; second+=d*d; last=r;
            }
            rowwork+=q;
            if(abs(d)*d*d>mass) tail+=q;
            b[i]+=q; b[i+1]+=q;
        }
        assert(rowwork<=mass/2);
        if(__int128(8*r)*(8*r)*(8*r)<mass*mass) early+=rowwork;
        far+=tail;
        T+=rowwork;
        int start=0;
        while(!b.empty() && b.back()==0) b.pop_back();
        while(start<(int)b.size() && b[start]==0) start++;
        b.erase(b.begin(),b.begin()+start);
        left+=2*start-1;
        a.swap(b); r++;
    }
    assert(settled==mass && first==2*T && second==2*T && last==r-1);
    assert(mass==1 || (!(r%2) && upper==r && !prev));
    printf("%lld %d %lld %d %lld %lld %.10Lf %.10Lf", (long long)mass,r,(long long)T,width,
           (long long)early,(long long)far,r/S,T/(S*mass));
    if(sample) for(auto &row:profile) for(I x:row) printf(" %lld",(long long)x);
    puts("");
}
int main(){
    set<I> masses;
    for(int i=1;i<=1024;i++) masses.insert(i);
    mt19937 gen(5489);
    for(int i=0;i<64;i++) masses.insert(1025+gen()%200000);
    for(int n=11;n<=27;n++){
        if(n<=21 || n%3==0) masses.insert(1LL<<n);
        if(n<=20) for(int j:{-2,-1,1,2}) masses.insert((1LL<<n)+j);
    }
    for(int x:{999999,1000000,1000001,10000019}) masses.insert(x);
    for(I x:masses) simulate(x);
}
