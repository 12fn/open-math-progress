// All labelled graphs with n vertices (n <= 8). H is the complement of G. Direct test of the definition by cuts:
// G is s-maximal iff for every set U at most half of the pairs between U and the rest are edges of H.
// Counts the s-maximal graphs G and those where G - v is s-maximal for no vertex v.
#include <cstdio>
#include <cstdlib>
int A[8];
static bool smax(int all) {              // the graph on the vertex set "all"
    int n = __builtin_popcount(all);
    for (int U = (all - 1) & all; U; U = (U - 1) & all) {
        int k = __builtin_popcount(U), c = 0;
        for (int x = U; x; x &= x - 1) c += __builtin_popcount(A[__builtin_ctz(x)] & all & ~U);
        if (2 * c > k * (n - k)) return false;
    }
    return true;
}
int main(int argc, char **argv) {
    int n = argc > 1 ? atoi(argv[1]) : 7, e = n * (n - 1) / 2, full = (1 << n) - 1;
    long total = 0, bad = 0, two_regular = 0;
    for (long m = 0; m < 1L << e; m++) {
        for (int i = 0; i < n; i++) A[i] = 0;
        int b = 0;
        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++, b++) if (m >> b & 1) A[i] |= 1 << j, A[j] |= 1 << i;
        bool ok = true;
        for (int i = 0; i < n && ok; i++) ok = 2 * __builtin_popcount(A[i]) <= n - 1;    // sets with one vertex first
        if (!ok || !smax(full)) continue;
        total++;
        bool good = false;
        for (int v = 0; v < n && !good; v++) good = smax(full & ~(1 << v));
        if (good) continue;
        bad++;
        int seen = 1, old = 0;           // is H one cycle through all vertices?
        while (seen != old) { old = seen; for (int i = 0; i < n; i++) if (old >> i & 1) seen |= A[i]; }
        bool two = seen == full;
        for (int i = 0; i < n; i++) two = two && __builtin_popcount(A[i]) == 2;
        two_regular += two;
    }
    printf("n = %d: %ld labelled s-maximal graphs, %ld without a good vertex, %ld of them complements of the n-cycle\n",
           n, total, bad, two_regular);
}
