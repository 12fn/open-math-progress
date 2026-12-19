// Direct, finite partition counts for selected half-arguments t from stdin.
// Compiles as C++17. No series or Hecke recurrences. One processor.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using byte_t = uint8_t;
using i64 = int64_t;
static i64 tri(i64 n) { return n*(n+1)/2; }

int main() {
    vector<int> ts;
    for (int t; cin >> t;) {
        if (t<0 || t>3000000) return 2;
        ts.push_back(t);
    }
    if (!cin.eof() || ts.empty()) return 2;
    sort(ts.begin(), ts.end());
    ts.erase(unique(ts.begin(),ts.end()),ts.end());
    int top = ts.back();
    vector<byte_t> P(top+1), dist(top+1), literal(ts.size());
    P[0]=1;
    for (int m=0; m<=2*top; ++m) {
        // P[u] = # partitions of u into <= m positive parts. By conjugation
        // these are partitions with parts <= m. Insert any number of m's.
        // Future baseline costs at least ceil(m/2), so larger u are dead.
        if (m) for (int u=m; u<=top-(m+1)/2; ++u) P[u]+=P[u-m];

        // A distinct partition of length m minus (1,...,m) in increasing
        // order is a nonnegative weakly increasing m-tuple.
        if (tri(m)<=top) {
            int cost=tri(m);
            for (int u=0; u<=top-cost; ++u) dist[u+cost]+=P[u];
        }

        // Literal rule at 2t, fixed length m. Increasing order, e evens
        // then o=m-e odds (o even). Subtract (2,4,...,2e,(2e+1)^o)
        // and halve. Exactly the weakly increasing nonnegative m-tuples
        // of sum t-cost remain. Cost = T_m - o^2/2, increasing with e.
        for (auto it=ts.rbegin(); it!=ts.rend() && 2*(*it)>=m; ++it) {
            int t=*it;
            unsigned total=0;
            for (i64 o=m-(m%2); o>=0; o-=2) {
                i64 u=t-tri(m)+o*o/2;
                if (u<0) break;
                total+=P[u];
            }
            literal[(it.base()-ts.begin())-1]+=total;
        }
    }
    for (size_t i=0; i<ts.size(); ++i) {
        // Count ordered pairs of distinct partitions by the two weights.
        int t=ts[i];
        uint64_t pairs=0;
        for (int a=0; a<=t; ++a) pairs+=unsigned(dist[a])*dist[t-a];
        // uint8_t wraps modulo 256, preserving reductions modulo 64 and 16.
        cout<<t<<' '<<(literal[i]%64)<<' '<<(pairs%64)<<'\n';
    }
}
