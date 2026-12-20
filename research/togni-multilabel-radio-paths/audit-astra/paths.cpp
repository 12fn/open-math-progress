// Exhaustive path search, no boundary assumptions and no input certificates.
// g++ -O3 -std=c++17 -Wall -Wextra -pedantic paths.cpp -o paths
// ./paths k m [min_height [max_height [vertex_cutoff]]]
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = std::uint64_t;
using namespace std;
static int low(Mask x) {return __builtin_ctzll(x);} // only on nonzero masks
static Mask extend(Mask x) {return (x<<1) | x | (x>>1);}

template<int K>
struct Solver {
    const int m,H,limit;
    const Mask all;
    using Allowed = array<Mask,K>;
    vector<Mask> columns, witness;
    uint64_t nodes = 0;
    Solver(int m,int h,int lim) : m(m),H(h),limit(lim),
        all(h == 64 ? ~Mask(0) : (Mask(1)<<h)-1) {columns.reserve(limit);}

    // remaining labels for the next vertex in increasing order
    bool choose(const Allowed &a, Mask avail, int left, Mask chosen) {
        while (avail) {
            int y=low(avail);
            Mask with=chosen | (Mask(1)<<y);
            avail &= avail-1;
            if (left==1) {
                if (place(a,with)) return true;
            } else {
                if (y + (K+1)*(left-1) >= H) break;
                // cutoff y+K+1 < H by previous test
                if (choose(a,avail & (~Mask(0) << (y+K+1)),left-1,with)) return true;
            }
        }
        return false;
    }
    bool place(const Allowed &a, Mask b) {
        ++nodes;
        columns.push_back(b);
        if (columns.size()>witness.size()) {
            witness=columns;
            if (int(witness.size()) == limit) return true;
        }
        // a[j] allowed j+1 places past the OLD prefix. The new column
        // forbids vertical displacement <= K-d at horizontal distance d.
        Allowed next;
        Mask forbidden=b;
        for (int d=K;d>=1;--d) {
            next[d-1]=(d==K?all:a[d]) & ~forbidden;
            forbidden=extend(forbidden);
        }
        if (choose(next,next[0],m,0)) return true;
        columns.pop_back();
        return false;
    }
    void run() {
        Allowed a;
        a.fill(all);
        bool cut=choose(a,all,m,0);
        cout<<K<<' '<<m<<' '<<H<<' '<<(cut?"at_least":"max")<<' '<<witness.size()<<' '<<nodes;
        for (Mask b:witness) {
            cout<<' ';
            for (;b;b&=b-1) {
                cout<<low(b);
                if (b & (b-1)) cout<<',';
            }
        }
        cout<<endl;
    }
};
int main(int argc,char**argv) {
    if (argc<3 || argc>6) throw invalid_argument("usage: paths k m [Hmin [Hmax [n_cap]]]");
    int k=stoi(argv[1]), m=stoi(argv[2]);
    if ((k!=4&&k!=6)||m<1||m>13) throw invalid_argument("k or m");
    int s=((k+1)*(k+1)+1)/2;
    int lo=argc>3?stoi(argv[3]):(m-1)*(k+1)+1, hi=argc>4?stoi(argv[4]):s*m-1;
    int cap=argc>5?stoi(argv[5]):(k==4?104*m+223:600*m+2268);
    if (lo<1||hi>64||lo>hi||cap<1||cap>12000) throw invalid_argument("height or cap");
    for(int h=lo;h<=hi;h++) {
        if (k==4) Solver<4>(m,h,cap).run();
        else Solver<6>(m,h,cap).run();
    }
}
