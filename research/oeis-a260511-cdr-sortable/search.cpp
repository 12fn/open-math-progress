// Forward first moves, contracting the newly made pair. No graph criterion.
// Usage: ./search [optional binary output] > counts.txt
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <vector>

using namespace std;
using Order = array<int, 10>; // zero based magnitudes
using Byte = unsigned char;

struct Step {
    const Byte *row;
    unsigned toggle;
};

// Rank the unsigned word after deleting "drop" and closing the hole.
size_t index_after(const Order &q, int n, int drop) {
    unsigned available = ((1U << n) - 1) ^ (1U << drop);
    size_t rank = 0;
    int radix = n-1;
    for (int i = 0; i < n; ++i) {
        if (q[i] == drop) continue;
        unsigned bit = 1U << q[i];
        rank = rank*radix-- + popcount(available & (bit-1));
        available ^= bit;
    }
    return rank;
}

// sign bit k means that magnitude k+1 is negative. Remove bit b.
unsigned erase_bit(unsigned s, int b) {
    unsigned low = (1U << b) - 1;
    return (s & low) | ((s >> 1) & ~low);
}

int main(int argc, char **argv) {
    FILE *out = argc == 2 ? fopen(argv[1], "wb") : nullptr;
    if (argc > 2 || (argc == 2 && !out)) return 1;
    vector<Byte> prev;
    size_t factorial = 1;
    for (int n = 1; n <= 10; ++n) {
        factorial *= n;
        const unsigned signs = 1U << n;
        const unsigned width = (signs + 7)/8;
        const unsigned lastWidth = (signs/2 + 7)/8;
        vector<Byte> now(factorial*width);
        Order p;
        iota(p.begin(), p.end(), 0);
        size_t r = 0;
        uint64_t bins[10][11][11] = {};
        do {
            int pos[10];
            for (int j=0; j<n; ++j) pos[p[j]]=j;
            Step step[9][2];
            for (int k=0; k<n-1; ++k) {
                int lo=min(pos[k],pos[k+1]), hi=max(pos[k],pos[k+1]);
                for (int negative=0; negative<=1; ++negative) {
                    // Negative smaller letter => both pointers on the left.
                    int a=lo+1-negative, b=hi+1-negative;
                    Order q=p;
                    reverse(q.begin()+a, q.begin()+b);
                    unsigned flips=0;
                    for (int t=a; t<b; ++t) flips |= 1U << p[t];
                    size_t dest=index_after(q,n,k+1);
                    step[k][negative]={prev.data()+dest*lastWidth, flips};
                }
            }
            Byte *row=now.data()+r*width;
            for (unsigned s=0; s<signs; ++s) {
                bool yes=(r==0 && s==0);
                unsigned choices=(s ^ (s >> 1)) & (signs/2-1);
                while (!yes && choices) {
                    int k=countr_zero(choices);
                    choices &= choices-1;
                    Step d=step[k][(s >> k)&1];
                    unsigned z=erase_bit(s ^ d.toggle,k+1);
                    yes=(d.row[z/8] >> (z%8)) & 1;
                }
                if (yes) {
                    row[s/8] |= 1U << (s%8);
                    ++bins[p[0]][n>1 ? p[1]+1 : 0][popcount(s)];
                }
            }
            ++r;
        } while (next_permutation(p.begin(), p.begin()+n));
        if (r != factorial) return 2;
        if (out && fwrite(now.data(),1,now.size(),out)!=now.size()) return 3;
        uint64_t total=0;
        for (int i=0; i<n; ++i) for (int j=(n==1 ? 0 : 1); j<= (n==1 ? 0 : n); ++j) {
            if (i+1==j) continue;
            printf("P %d %d %d",n,i+1,j);
            for (int k=0; k<=n; ++k) {
                printf(" %llu",(unsigned long long)bins[i][j][k]);
                total+=bins[i][j][k];
            }
            puts("");
        }
        printf("T %d %llu\n",n,(unsigned long long)total);
        fprintf(stderr,"forward %d %llu\n",n,(unsigned long long)total);
        fflush(stdout);
        prev.swap(now);
    }
    if (out && fclose(out)) return 4;
    return ferror(stdout) ? 5 : 0;
}
