// Exact game domination numbers of small a x b king graphs, both players may play every legal move (Table 1 of the paper).
// Usage: boards a b          prints gamma_g and gamma_g'
//        boards a b T [B]    decides only whether gamma_g <= T. The table has 2^B places of 24 bytes, B = 23 by default
//        boards a b T B lowering   the same, but Dominator may only play moves that lower tau. This is NOT the domination game, see bound.py
// A position is the set U of cells that are not dominated. tau(U) = least number of kings that dominate U.
// Facts used for pruning: a move lowers tau by at most 1, so at least tau(U) moves remain;
// Dominator can play a smallest dominating set, so at most 2 tau(U) - 1 (Dominator to move) or 2 tau(U) (Staller to move) moves remain;
// Continuation Principle: for Dominator only moves with an inclusion-maximal, for Staller only moves with an inclusion-minimal set of new cells matter.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
typedef unsigned __int128 Set;

static int a, b, n;
static bool lowering = false;
static Set nb[128];
static vector<vector<int>> sym;
static int low(Set x) { uint64_t p = (uint64_t)x; return p ? __builtin_ctzll(p) : 64 + __builtin_ctzll((uint64_t)(x >> 64)); }
static int size(Set x) { return __builtin_popcountll((uint64_t)x) + __builtin_popcountll((uint64_t)(x >> 64)); }
struct Hash { size_t operator()(const Set &x) const {
    uint64_t p = (uint64_t)x, q = (uint64_t)(x >> 64);
    p *= 0x9E3779B97F4A7C15ULL; q = (q ^ (p >> 31)) * 0xC2B2AE3D27D4EB4FULL; return q ^ (q >> 29) ^ p; } };

// Can t kings dominate u? The first cell (row by row) is best dominated from the row below, in one of three columns.
static bool cover(Set u, int t) {
    if (!u) return true;
    if (t <= 0) return false;
    Set v = u; int c = 0;                   // cells at distance 3 or more need different kings
    while (v) {
        int i = low(v), x = i / b, y = i % b;
        if (++c > t) return false;
        for (int p = x; p <= min(a - 1, x + 2); p++) for (int q = max(0, y - 2); q <= min(b - 1, y + 2); q++) v &= ~((Set)1 << (p * b + q));
    }
    int i = low(u), x = min(a - 1, i / b + 1), y = i % b;
    for (int d = 1; d >= -1; d--) if (y + d >= 0 && y + d < b && cover(u & ~nb[x * b + y + d], t - 1)) return true;
    return false;
}
static Set canon(Set u) {
    Set m = u;
    for (auto &p : sym) { Set v = 0, w = u; while (w) { int i = low(w); w &= w - 1; v |= (Set)1 << p[i]; } if (v < m) m = v; }
    return m;
}
// Table of positions: tau, and bounds for the number of remaining moves for each player to move. Open addressing, no position is ever lost.
struct Entry { uint64_t p, q; signed char tau, lo[2], hi[2]; };
static vector<Entry> table;
static size_t entries = 0;
static size_t find(Set u) {                 // index of u, or of the empty place where it belongs
    size_t m = table.size() - 1, i = Hash()(u) & m;
    while (table[i].tau && (table[i].p != (uint64_t)u || table[i].q != (uint64_t)(u >> 64))) i = (i + 1) & m;
    return i;
}
static void insert(Set u, int tau) {
    if (10 * (entries + 1) > 9 * table.size()) { fprintf(stderr, "table full, no result\n"); exit(3); }
    entries++;
    table[find(u)] = {(uint64_t)u, (uint64_t)(u >> 64), (signed char)tau, {(signed char)tau, (signed char)tau}, {(signed char)(2 * tau), (signed char)(2 * tau - 1)}};
}

// Can Dominator make sure that at most t more moves are played? u is canonical, not empty, and c = tau(u). dom: Dominator is to move.
static bool within(Set u, int c, bool dom, int t) {
    if (t >= (dom ? 2 * c - 1 : 2 * c)) return true;
    if (t < c) return false;
    size_t at = find(u);
    if (!table[at].tau) insert(u, c);
    else if (table[at].hi[dom] <= t) return true;
    else if (table[at].lo[dom] > t) return false;
    vector<Set> g;
    for (int i = 0; i < n; i++) if (nb[i] & u) g.push_back(nb[i] & u);
    sort(g.begin(), g.end(), [&](Set p, Set q) { int x = size(p), y = size(q); return x != y ? (dom ? x > y : x < y) : p < q; });
    g.erase(unique(g.begin(), g.end()), g.end());
    struct Next { int c; Set u; };
    vector<Next> next;                      // positions after the moves that matter
    vector<Set> kept;
    for (Set h : g) {
        bool ok = true;
        if (!(lowering && dom))             // the Continuation Principle is not proved for the restricted game, so there Dominator tries every move
            for (Set e : kept) if (dom ? !(h & ~e) : !(e & ~h)) { ok = false; break; }
        if (!ok) continue;
        kept.push_back(h);
        Set v = u & ~h;
        int left = cover(v, c - 1) ? c - 1 : c;
        if (lowering && dom && left == c) continue;
        next.push_back({left, v ? canon(v) : v});
    }
    stable_sort(next.begin(), next.end(), [&](const Next &x, const Next &y) { return dom ? x.c < y.c : x.c > y.c; });
    bool res = !dom, known = false;
    for (auto &x : next) {                  // is the answer clear from a position already searched?
        if (!x.u) { if (dom) { res = true; known = true; break; } continue; }
        size_t e = find(x.u);
        if (table[e].tau && (dom ? table[e].hi[0] <= t - 1 : table[e].lo[1] > t - 1)) { res = dom; known = true; break; }
    }
    if (!known) for (auto &x : next) if ((x.u ? within(x.u, x.c, !dom, t - 1) : true) == dom) { res = dom; break; }
    Entry &s = table[find(u)];
    if (res) s.hi[dom] = min<int>(s.hi[dom], t); else s.lo[dom] = max<int>(s.lo[dom], t + 1);
    return res;
}
int main(int argc, char **argv) {
    if (argc < 3) return 2;
    a = atoi(argv[1]); b = atoi(argv[2]); n = a * b;
    if (n > 127) return 2;
    table.assign((size_t)1 << (argc > 4 ? atoi(argv[4]) : 23), Entry{});
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (abs(i / b - j / b) <= 1 && abs(i % b - j % b) <= 1) nb[i] |= (Set)1 << j;
    for (int s = 1; s < (a == b ? 8 : 4); s++) {
        vector<int> p(n);
        for (int i = 0; i < n; i++) { int x = i / b, y = i % b; if (s & 1) x = a - 1 - x; if (s & 2) y = b - 1 - y; if (s & 4) swap(x, y); p[i] = x * b + y; }
        sym.push_back(p);
    }
    Set all = ((Set)1 << n) - 1;
    lowering = argc > 5;
    int K = 0;
    while (!cover(all, K)) K++;
    if (argc > 3) {
        int T = atoi(argv[3]);
        bool w = within(all, K, true, T);
        printf("%dx%d: %s %s %d", a, b, lowering ? "length if Dominator must lower tau" : "gamma_g", w ? "<=" : ">", T);
    } else {
        int v[2];
        for (int d = 0; d < 2; d++) { int t = 1; while (!within(all, K, d, t)) t++; v[d] = t; }
        printf("%dx%d: gamma = %d, gamma_g = %d, gamma_g' = %d", a, b, K, v[1], v[0]);
    }
    printf("   (%zu positions)\n", entries);
}
