// Optional upper search, independent of the shortest-gap and DAG checkers.
// By a translation and unit multiplication we can start 0,g where g is the
// smallest gcd(d,v) of any difference. Every resulting gap is at least g.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
using Bits = __uint128_t;
int v, k, limit, x[7], gap;
long long found;

void extend(int size, Bits used, Bits saturated, int cost) {
    if (size == k) {
        if (found++ < 20) {
            std::printf("  %d %d", v, cost);
            for (int i=0; i<k; ++i) std::printf(" %d",x[i]);
            std::puts("");
        }
        return;
    }
    for (int a=x[size-1]+gap; a+(k-size)*gap<=v; ++a) {
        Bits u=used, t=saturated;
        int c=cost, j=0;
        for (; j<size; ++j) {
            int d=a-x[j];
            d=std::min(d,v-d);
            Bits bit=Bits(1)<<d;
            if (t & bit) break;
            if (!(u & bit) && ++c > limit) break;
            if (2*d==v || (u & bit)) t |= bit;
            u |= bit;
        }
        if (j==size) {
            x[size]=a;
            extend(size+1,u,t,c);
        }
    }
}
int main(int argc,char** argv) {
    if (argc!=2) return 2;
    v=std::atoi(argv[1]);
    if (!(173<=v && v<=179) && !(163<=v && v<=167)) return 2;
    k=(v>=170 ? 6 : 7);
    limit=(k==6 ? 8 : 11);
    for (gap=1; gap*k<=v; ++gap) {
        if (v%gap==0) {
            x[1]=gap;
            extend(2,Bits(1)<<gap,0,1);
        }
    }
    std::printf("%d total %lld\n",v,found);
    return found!=0;
}
