// Search in subcubic caterpillars with both ends of the path bare.
// Index B+m represents a path with log2(B) inner vertices, and a
// pendant vertex at each set bit of m, counting from the left.
#include <cstdint>
#include <bit>
#include <iostream>
#include <vector>
#include <algorithm>
using namespace std;
using U = uint32_t;
int main(int argc,char** argv) {
    int maxBits = argc==2 ? stoi(argv[1]) : 25;
    if (maxBits<2 || maxBits>31) return 2;
    vector<uint8_t> g(size_t(2)<<maxBits);
    g[0]=1; // order 1
    g[1]=2; // order 2
    g[2]=0; // order 3
    g[3]=1; // claw
    int best[32]; fill_n(best,32,100);
    for (int k=2;k<=maxBits;k++) {
        U B=1u<<k;
        for(U m=0; m<B; m++) {
            U s=0;
            for(U a=m; a; a&=a-1) s |= 1u<<g[B+m-(a & -a)];
            // If end's neighbour has a pendant, taking that end is
            // isomorphic to taking the pendant. No pair on that side.
            if (!(m&1)) {
                s |= 1u<<g[(B+m)/2];
                U j = m&2 ? (B+m-2)/2 : (B+m)/4;
                s |= 1u<<g[j];
            }
            if (!(m&(B/2))) {
                s |= 1u<<g[B/2+m];
                U j = m&(B/4) ? B/2+m-B/4 : B/4+m;
                s |= 1u<<g[j];
            }
            int v=countr_one(s);
            if (v>=32) return 3;
            g[B+m]=v;
            if (v>=12 && popcount(m)<best[v]) {
                best[v]=popcount(m);
                cout << "G="<<v<<" inner="<<k<<" mask="<<m
                     <<" branches="<<best[v]<<" vertices="<<best[v]+k+2<<endl;
            }
        }
    }
}
