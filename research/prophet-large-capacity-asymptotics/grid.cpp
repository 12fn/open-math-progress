// Backward recursion. See proof.md for units, indexing and error bounds.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using u64 = uint64_t;
using u128 = __uint128_t;
using std::vector;
constexpr u64 unit = u64(1) << 59;
constexpr int digits = 100000000;
static void check(bool b) { if (!b) throw std::runtime_error("invalid parameters"); }

struct Kernel {
    int left;
    vector<u64> w;
    Kernel(int d, int half) : left(-10*d+half), w(20*d+1-half) {
        u128 total = 0;
        for (u64 &x : w) {
            std::cin >> x;
            total += x;
        }
        check(std::cin.good() && total <= (u128(1)<<64));
    }
    u64 apply(const u64 *v) const {
        u128 acc = 0;
        for (size_t j=0; j<w.size(); ++j)
            acc += u128(w[j]) * v[j];
        return u64(acc >> 64);
    }
};

// M^2 steps per unit length in block 0, last block in forward time.
// The grid for the endpoint of a step in block j has unit 2^(-j)/(M*d).
u64 solve(int M, int d, int J, int c, int rebate, bool trace) {
    check(4<=M && M<=256 && M%2==0 && 2<=d && d<=128 && 0<=J && J<=20);
    check(0<c && c<=digits && (rebate==0 || rebate==1));
    const Kernel even(d,0), odd(d,1);
    int R=13*M*d, mid=R+10*d;
    vector<u64> next(2*mid+1), now(2*mid+1);
    for (int i=0; i<=R; ++i) next[mid+i]=u128(unit)*i/(M*d);
    // The guard cells outside [-R,R] always stay zero.
    int first=0; // entries below first vanish
    for (int j=0; j<=J; ++j) {
        int steps=(j==J ? M*M : 3*M*M/4);
        for (int l=steps; l>=1; --l) {
            bool change=(j<J && l==1);
            u128 den=(u128(digits)*M*M) << (2*j+(change && rebate ? 2 : 0));
            u64 fee=(u128(unit)*c+den-1)/den;
            int lo=std::clamp((first-10*d)*(change?2:1),-R,R+1);
            std::fill(now.begin()+mid-R,now.begin()+mid+lo,0);
            #pragma omp parallel for schedule(static)
            for (int i=lo; i<=R; ++i) {
                // floor(i/2), including on negative sites
                int p=change ? (i+2*R)/2-R : i;
                const Kernel &k=(change && i!=2*p) ? odd : even;
                u64 val=k.apply(&next[mid+p+k.left]);
                now[mid+i]=val>fee ? val-fee : 0;
            }
            first=lo;
            while (first<=R && now[mid+first]==0) ++first;
            now.swap(next);
        }
        if (trace) std::cerr << "block " << j << " zero_site " << next[mid]
                              << " first " << first << '\n';
    }
    return next[mid];
}

int main(int argc, char **argv) {
    check(argc==6 || argc==7);
    u64 v=solve(std::stoi(argv[1]),std::stoi(argv[2]),std::stoi(argv[3]),
                std::stoi(argv[4]),std::stoi(argv[5]),argc==7);
    std::cout << v << '\n';
}
