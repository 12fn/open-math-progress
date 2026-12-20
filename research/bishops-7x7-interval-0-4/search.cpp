// Generate the complete single-colour census, and a board at maximum frequency.
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
#include <utility>
using namespace std;
using H = array<int,5>;
struct Entry { uint64_t count = 0, board = 0; };
using Census = map<H,Entry>;
Census tabulate(int parity) {
    vector<int> square;
    int id[49] = {};
    for (int i=0; i<49; i++) if (i%2==parity) {
        id[i] = square.size();
        square.push_back(i);
    }
    unsigned n = square.size();
    uint32_t ray[25][4] = {};
    for (unsigned i=0; i<n; ++i) {
        int d=0;
        for (int dr : {-1,1}) for (int dc : {-1,1}) {
            int r=square[i]/7, c=square[i]%7;
            for (;;) {
                r+=dr; c+=dc;
                if (r<0 || r>=7 || c<0 || c>=7) break;
                ray[i][d] |= 1u << id[7*r+c];
            }
            d++;
        }
    }
    Census out;
    const uint32_t end = 1u << n;
    for (uint32_t b=0; b<end; ++b) {
        H h{};
        for (uint32_t v=(end-1)^b; v; v&=v-1) {
            int a=0;
            for (auto m : ray[__builtin_ctz(v)]) a += (b&m)!=0;
            ++h[a];
        }
        auto &e = out[h];
        if (!e.count++) for (unsigned i=0; i<n; ++i)
            if ((b>>i)&1) e.board |= uint64_t(1)<<square[i];
    }
    return out;
}
int main() {
    auto ev=tabulate(0), od=tabulate(1);
    for (auto p : {&ev,&od}) for (const auto &[h,e] : *p) {
        cout << (p==&od);
        for (int x : h) cout << ' ' << x;
        cout << ' ' << e.count << '\n';
    }
    bool found=false;
    for (int t=9; t>=1; --t) {
        int pairs=0;
        uint64_t ways=0;
        for (const auto &[h,e] : ev) {
            H k{};
            for (int i=0;i<5;i++) k[i]=t-h[i];
            if (!od.count(k)) continue;
            auto &f=od.at(k);
            ++pairs;
            ways+=e.count*f.count;
            if (!found) {
                found=true;
                for (int i=0;i<49;i++) {
                    cout << (((e.board|f.board)>>i)&1 ? 'B' : '.');
                    if (i%7==6) cout << '\n';
                }
            }
        }
        cerr << "t=" << t << " pairs=" << pairs << " boards=" << ways << '\n';
        if (found) return 0;
    }
    return 1;
}
