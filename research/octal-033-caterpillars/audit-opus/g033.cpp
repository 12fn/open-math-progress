// Independent audit solver for the octal graph game 0.33 (normal play).
// Rule (Beaudou et al., Def. 5 / code 0.33): a move removes a set of 1 or 2 vertices inducing a
// connected subgraph (a vertex, or the two ends of an edge), such that the remaining induced graph
// is empty or connected (digit 3 = 1 + 2: "leave nothing" or "leave one component").
// Two solvers: (L) memo on labelled vertex mask, any graph; (C) memo on an AHU canonical code of the
// induced tree (trees only). They must agree.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;

int N;
vector<u64> adj;
vector<pair<int,int>> edges;

bool connected(u64 m) {
    if (!m) return true;
    u64 seen = m & (~m + 1), frontier = seen;
    while (frontier) {
        u64 nf = 0;
        for (u64 f = frontier; f; f &= f - 1) nf |= adj[__builtin_ctzll(f)];
        nf &= m & ~seen;
        seen |= nf;
        frontier = nf;
    }
    return seen == m;
}

template <class F> void moves(u64 m, F f) {
    for (u64 t = m; t; t &= t - 1) {
        int v = __builtin_ctzll(t);
        u64 r = m & ~(1ULL << v);
        if (r == 0 || connected(r)) f(r);
    }
    for (auto &e : edges) {
        u64 b = (1ULL << e.first) | (1ULL << e.second);
        if ((m & b) != b) continue;
        u64 r = m & ~b;
        if (r == 0 || connected(r)) f(r);
    }
}

unordered_map<u64, unsigned char> memoL;
int gL(u64 m) {
    if (!m) return 0;
    auto it = memoL.find(m);
    if (it != memoL.end()) return it->second;
    u64 seenv[2] = {0, 0};
    moves(m, [&](u64 r) { int g = gL(r); if (g >= 128) abort(); seenv[g >> 6] |= 1ULL << (g & 63); });
    int g = 0;
    while (seenv[g >> 6] >> (g & 63) & 1) g++;
    memoL[m] = g;
    return g;
}

// AHU canonical code of the induced subgraph on m (must be a tree)
string enc(int v, int par, u64 m) {
    vector<string> ch;
    for (u64 t = adj[v] & m; t; t &= t - 1) {
        int w = __builtin_ctzll(t);
        if (w != par) ch.push_back(enc(w, v, m));
    }
    sort(ch.begin(), ch.end());
    string s = "(";
    for (auto &c : ch) s += c;
    s += ")";
    return s;
}
string canon(u64 m) {
    int k = __builtin_popcountll(m);
    // tree check
    int ec = 0;
    for (u64 t = m; t; t &= t - 1) ec += __builtin_popcountll(adj[__builtin_ctzll(t)] & m);
    if (ec / 2 != k - 1 || !connected(m)) { fprintf(stderr, "non-tree position\n"); abort(); }
    // find centre(s) by leaf peeling
    u64 rem = m;
    while (__builtin_popcountll(rem) > 2) {
        u64 leaves = 0;
        for (u64 t = rem; t; t &= t - 1) {
            int v = __builtin_ctzll(t);
            if (__builtin_popcountll(adj[v] & rem) <= 1) leaves |= 1ULL << v;
        }
        rem &= ~leaves;
    }
    string best;
    for (u64 t = rem; t; t &= t - 1) {
        string s = enc(__builtin_ctzll(t), -1, m);
        if (best.empty() || s < best) best = s;
    }
    if (__builtin_popcountll(rem) == 2) best = "2" + best; else best = "1" + best;
    return best;
}
unordered_map<string, unsigned char> memoC;
int gC(u64 m) {
    if (!m) return 0;
    string c = canon(m);
    auto it = memoC.find(c);
    if (it != memoC.end()) return it->second;
    u64 seenv[2] = {0, 0};
    moves(m, [&](u64 r) { int g = gC(r); seenv[g >> 6] |= 1ULL << (g & 63); });
    int g = 0;
    while (seenv[g >> 6] >> (g & 63) & 1) g++;
    memoC[c] = g;
    return g;
}

void setgraph(int n, const vector<pair<int,int>> &E) {
    N = n; adj.assign(n, 0); edges = E;
    for (auto &e : E) { adj[e.first] |= 1ULL << e.second; adj[e.second] |= 1ULL << e.first; }
    memoL.clear(); memoC.clear();
}
u64 full() { return N == 64 ? ~0ULL : ((1ULL << N) - 1); }

vector<pair<int,int>> caterpillar(int p, const vector<int> &par) {
    vector<pair<int,int>> E;
    for (int i = 0; i + 1 < p; i++) E.push_back({i, i + 1});
    for (size_t j = 0; j < par.size(); j++) E.push_back({par[j], p + (int)j});
    return E;
}

int main(int argc, char **argv) {
    string mode = argc > 1 ? argv[1] : "all";
    if (mode == "sanity" || mode == "all") {
        // paths: expect n mod 3; cycles (labelled solver only): expect n mod 3 for n>=3
        for (int n = 1; n <= 30; n++) {
            vector<pair<int,int>> E; for (int i = 0; i + 1 < n; i++) E.push_back({i, i + 1});
            setgraph(n, E); int a = gL(full()); int b = gC(full());
            if (a != n % 3 || b != a) { printf("PATH FAIL n=%d L=%d C=%d\n", n, a, b); return 1; }
        }
        printf("paths P1..P30: G = n mod 3 (both solvers)\n");
        for (int n = 3; n <= 30; n++) {
            vector<pair<int,int>> E; for (int i = 0; i < n; i++) E.push_back({i, (i + 1) % n});
            setgraph(n, E); int a = gL(full());
            if (a != n % 3) { printf("CYCLE FAIL n=%d L=%d\n", n, a); return 1; }
        }
        printf("cycles C3..C30: G = n mod 3 (labelled solver)\n");
        // stars K_{1,k}
        printf("stars K1,k k=1..12:");
        for (int k = 1; k <= 12; k++) {
            vector<pair<int,int>> E; for (int i = 1; i <= k; i++) E.push_back({0, i});
            setgraph(k + 1, E); int a = gL(full()), b = gC(full());
            if (a != b) { printf("STAR MISMATCH\n"); return 1; }
            printf(" %d", a);
        }
        printf("\n");
        // complete graphs K_n: any 1 or 2 removal leaves K_{n-1},K_{n-2}: n mod 3
        for (int n = 1; n <= 12; n++) {
            vector<pair<int,int>> E; for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) E.push_back({i, j});
            setgraph(n, E); int a = gL(full());
            if (a != n % 3) { printf("K FAIL %d %d\n", n, a); return 1; }
        }
        printf("complete K1..K12: G = n mod 3\n");
        // random trees: labelled vs canonical
        mt19937_64 rng(12345);
        int agree = 0;
        for (int it = 0; it < 400; it++) {
            int n = 2 + rng() % 21;
            vector<pair<int,int>> E;
            for (int v = 1; v < n; v++) E.push_back({(int)(rng() % v), v});
            setgraph(n, E);
            int a = gL(full()), b = gC(full());
            if (a != b) { printf("RANDOM TREE MISMATCH\n"); return 1; }
            agree++;
        }
        printf("random trees (n<=22): labelled == canonical on %d instances\n", agree);
        // small caterpillar maximum: best Grundy over all caterpillars with spine p and leaf masks
        for (int p = 1; p <= 14; p++) {
            int best = -1;
            for (int mask = 0; mask < (1 << p); mask++) {
                vector<int> par; for (int i = 0; i < p; i++) if (mask >> i & 1) par.push_back(i);
                setgraph(p + par.size(), caterpillar(p, par));
                int g = gC(full()); best = max(best, g);
            }
            printf("spine %2d, at most one leaf per spine vertex: max G = %d\n", p, best);
        }
    }
    if (mode == "targets" || mode == "all") {
        struct T { int g, p; vector<int> par; } ts[] = {
            {12, 25, {0,1,2,3,4,5,6,7,8,9,10,12,14,16,20,22,24}},
            {13, 30, {2,3,7,9,10,11,13,14,15,16,17,18,19,20,22,24,26}},
            {14, 33, {2,3,4,6,9,10,11,12,13,16,17,18,19,20,21,23,25,27,29}}};
        bool labelled = argc > 2 && string(argv[2]) == "L";
        for (auto &t : ts) {
            auto E = caterpillar(t.p, t.par);
            setgraph(t.p + t.par.size(), E);
            // caterpillar check: tree, removing leaves leaves a path
            int gc = gC(full());
            printf("claimed %d: vertices=%d canonical-solver G=%d (iso classes %zu)", t.g, N, gc, memoC.size());
            if (labelled) { int gl = gL(full()); printf(" labelled-solver G=%d (states %zu)", gl, memoL.size()); memoL.clear(); }
            // root options
            set<int> opts;
            moves(full(), [&](u64 r) { opts.insert(gC(r)); });
            printf(" root options:");
            for (int o : opts) printf(" %d", o);
            printf("\n");
            fflush(stdout);
        }
    }
    return 0;
}
