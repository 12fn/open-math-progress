// Independent exhaustive optimization for P_n. No input tables.
// No moment argument anywhere in this solver. -DWIDE raises the size
// limit from 63 to 127. The separate witness mode only seeks an upper bound.
// Build with g++ -O3 -std=c++17 exhaust.cpp -o exhaust
// Output (TSV): n, zero rule, k tried, pair nodes, singleton nodes,
//                status, then labels in vertex order on success (-1 = blank).
#include <cstring>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

#ifdef WIDE
using Mask = __uint128_t;
#else
using Mask = std::uint64_t;
#endif
constexpr int limit = sizeof(Mask)*8 - 1;
constexpr Mask bit(int i) { return Mask(1) << i; }
#ifdef WIDE
int count(Mask m) { return __builtin_popcountll(m) + __builtin_popcountll(m >> 64); }
int low(Mask m) { return std::uint64_t(m) ? __builtin_ctzll(m) : 64 + __builtin_ctzll(m>>64); }
int high(Mask m) { return m >> 64 ? 127 - __builtin_clzll(m>>64) : 63 - __builtin_clzll(m); }
#else
int count(Mask m) { return __builtin_popcountll(m); }
int low(Mask m) { return __builtin_ctzll(m); }
int high(Mask m) { return 63 - __builtin_clzll(m); }
#endif

struct Search {
    int n;
    Mask allowed = ~Mask(0); // all sources in every unrestricted run
    bool zero;
    std::vector<int> label;
    unsigned long long packs = 0, ends = 0;

    Search(int size, bool require) : n(size), zero(require), label(size, -1) {}

    // Each remaining target w gets one fresh source v with label |w-v|.
    // Its other possible hit can be ANY vertex, including an assigned one.
    bool singles(Mask targets, Mask sources, Mask radii) {
        ++ends;
        if (!targets) return true;
        // A required zero was assigned by finish(). Here zero may be
        // available only in the optional case.
        int best = -1, width = n + 1;
        Mask choices = 0;
        for (Mask t = targets; t; t &= t-1) {
            int w = low(t);
            Mask cand = 0;
            for (Mask s = sources; s; s &= s-1) {
                int v = low(s);
                if (radii & bit(std::abs(w-v))) cand |= bit(v);
            }
            if (!cand) return false;
            if (count(cand) < width) {
                best = w;
                choices = cand;
                width = count(cand);
            }
        }
        for (; choices; choices &= choices-1) {
            int v = low(choices), r = std::abs(v-best);
            label[v] = r;
            if (singles(targets ^ bit(best), sources ^ bit(v), radii ^ bit(r))) return true;
            label[v] = -1;
        }
        return false;
    }

    bool finish(Mask targets, Mask sources, Mask radii) {
        if (!zero) return singles(targets, sources, radii);
        // Reserve the zero source's own vertex for itself.
        for (Mask z = targets & sources; z; z &= z-1) {
            int w = low(z);
            label[w] = 0;
            if (singles(targets ^ bit(w), sources ^ bit(w), radii ^ 1)) return true;
            label[w] = -1;
        }
        return false;
    }

    // Select 'need' distinct positive radii. A selected r consumes targets
    // v-r and v+r, one source v and label r. Skipping r here leaves it
    // available to singles(). No masking of targets by occupied sources.
    bool pairs(int need, Mask pool, Mask targets, Mask sources, Mask radii) {
        ++packs;
        if (zero && !(targets & sources)) return false;
        if (!need) return finish(targets, sources, radii);
        if (count(pool) < need) return false;
        int best = -1, width = n + 1;
        Mask choices = 0;
        // Branch on the radius with fewest possible sources.
        Mask possible = 0;
        for (Mask p = pool; p; ) {
            int r = high(p);
            p ^= bit(r);
            Mask cand = allowed & sources & (targets << r) & (targets >> r);
            possible |= cand;
            if (!cand) {
                pool ^= bit(r);
                if (count(pool) < need) return false;
            } else if (count(cand) < width) {
                best = r;
                choices = cand;
                width = count(cand);
            }
        }
        if (allowed != ~Mask(0) && count(possible) < need) return false;
        pool ^= bit(best);
        if (count(pool) >= need && pairs(need, pool, targets, sources, radii)) return true;
        for (; choices; choices &= choices-1) {
            int v = low(choices);
            label[v] = best;
            if (pairs(need-1, pool, targets ^ bit(v-best) ^ bit(v+best),
                      sources ^ bit(v), radii ^ bit(best))) return true;
            label[v] = -1;
        }
        return false;
    }

    void solve(int only = 0, int window = -1) {
        Mask all = bit(n)-1;
        int maxpairs = (n-1)/2; // v-r and v+r in [0,n-1] implies 2r <= n-1
        Mask pool = bit(maxpairs+1)-2;
        for (int k = n-maxpairs; k <= n; ++k) {
            if (only && k != only) continue;
            packs = ends = 0;
            // Only for a witness request with an explicit window. Try
            // consecutive pair radii and a central band of pair sources.
            if (window >= 0) {
                allowed = 0;
                for (int i=k/2-window; i<k/2+n-k+window; ++i) allowed |= bit(i);
                pool = bit(n-k+1)-2;
            }
            bool ok = pairs(n-k, pool, all, all, all);
            std::printf("%d\t%s\t%d\t%llu\t%llu\t%s", n, zero?"required":"optional",
                        k, packs, ends, ok?"YES":"NO");
            if (ok) for (int x : label) std::printf("\t%d", x);
            std::puts("");
            std::fflush(stdout);
            if (ok) return;
        }
    }
};

int main(int argc, char **argv) {
    // Single k for a required-zero witness search, no optimality claim.
    if ((argc == 4 || argc == 5) && !std::strcmp(argv[1], "witness")) {
        int n = std::atoi(argv[2]), k = std::atoi(argv[3]);
        if (n < 1 || n > limit || k < n-(n-1)/2 || k > n) return 2;
        int window = argc == 5 ? std::atoi(argv[4]) : -1;
        if (window < -1 || window > k/2) return 2;
        Search(n, true).solve(k, window);
        return 0;
    }
    if (argc != 3) return 2;
    int first = std::atoi(argv[1]), last = std::atoi(argv[2]);
    if (first < 1 || first > last || last > limit) return 2;
    for (int n = first; n <= last; ++n) {
        Search(n, true).solve();
        Search(n, false).solve();
    }
}
