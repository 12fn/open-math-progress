// Lemma 7 of the paper, 5W >= 14r + 9h, and every step of its proof, after every round of phase 1. Staller plays at random, greedily, with look-ahead, or by a beam search.
// In the games the bound of Theorem 1 for the length and the growth of Phi are checked as well. The program stops with FAIL and exit code 1 at the first failure.
// Usage: count exhaust K ROUNDS | count games K SEED GAMES MODE | count beam K SEED WIDTH      (K = number of tiles in a row; MODE = 0 random, 1 greedy, 2 look-ahead, 3 provoking, 4 mixed)
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <set>
#include <string>
#include <vector>
using namespace std;

static int k, n, K, N;                      // tiles in a row, cells in a row, number of tiles, number of (odd,odd) tiles
static mt19937 rng;
static int rnd(int m) { return rng() % (unsigned)m; }

struct State {
    vector<unsigned char> dom;              // cells
    vector<unsigned char> used, d, m;       // tiles: taken by Dominator; dominated cells; moves assigned
    vector<int> first;                      // centre of the first window that hit the tile
    long W = 0; int r = 0, h = 0;
};

static int tile(int x, int y) { return x / 3 * k + y / 3; }
static char type(int t) { return "TPQE"[t / k % 2 * 2 + t % k % 2]; }   // rows and columns count from 0 here, so T = (even, even) = the paper's (odd, odd)
static void fail(const char *s) { fflush(stdout); fprintf(stderr, "FAIL: %s\n", s); exit(1); }

static State start() {
    State s; s.dom.assign(n * n, 0);
    s.used.assign(K, 0); s.d.assign(K, 0); s.m.assign(K, 0); s.first.assign(K, -1);
    return s;
}
template <class F> static void window(int c, F f) {
    int x = c / n, y = c % n;
    for (int a = max(0, x - 1); a <= min(n - 1, x + 1); a++)
        for (int b = max(0, y - 1); b <= min(n - 1, y + 1); b++) f(a, b);
}
static void dominator(State &s, int t) {
    if (s.used[t]) fail("tile taken twice");
    s.used[t] = 1;
    for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++) s.dom[(t / k * 3 + a) * n + t % k * 3 + b] = 1;
}
// Tiles in which a move at c dominates new cells, with the numbers of new cells.
static vector<pair<int,int>> hits(const State &s, int c) {
    vector<pair<int,int>> v;
    window(c, [&](int a, int b) {
        if (s.dom[a * n + b]) return;
        int t = tile(a, b);
        for (auto &p : v) if (p.first == t) { p.second++; return; }
        v.push_back({t, 1});
    });
    return v;
}
// Change of 5W - 14r - 9h by the move, or -1000 if the move is not legal.
static long change(const State &s, int c) {
    auto v = hits(s, c);
    if (v.empty()) return -1000;
    long g = -14;
    for (auto &p : v) {
        g += 5 * ((1L << (s.d[p.first] + p.second)) - (1L << s.d[p.first]));
        if (type(p.first) == 'T' && !s.d[p.first]) g -= 9;
    }
    return g;
}
static void staller(State &s, int c) {
    auto v = hits(s, c);
    int best = 0;
    for (auto &p : v) best = max(best, p.second);
    vector<int> top;
    for (auto &p : v) {
        int t = p.first;
        if (s.used[t]) fail("new cell in a used tile");
        if (!s.d[t]) { s.first[t] = c; if (type(t) == 'T') s.h++; }
        s.W += (1L << (s.d[t] + p.second)) - (1L << s.d[t]);
        s.d[t] += p.second;
        if (p.second == best) top.push_back(t);
    }
    s.m[top[rnd(top.size())]]++;            // any tile with the largest number of new cells
    window(c, [&](int a, int b) { s.dom[a * n + b] = 1; });
    s.r++;
}
static long value(const State &s) { return 5 * s.W - 14 * s.r - 9 * s.h; }

static long claims = 0, sideClaims = 0;     // how often the rules were used
// The proof of Lemma 7, step by step, for one position. The words "Step 1" etc. refer to the paper.
static void discharge(const State &s) {
    vector<long> q(K, 0), paid(K, 0);
    vector<int> sides(K, 0);
    set<pair<int,int>> blocks;              // (payer, centre of the window): each may serve one claimant
    long sum = 0;
    for (int t = 0; t < K; t++) if (!s.used[t]) {
        q[t] = 5 * ((1L << s.d[t]) - 1) - 14 * s.m[t] - (type(t) == 'T' && s.d[t] ? 9 : 0);
        sum += q[t];
        if (s.m[t] > s.d[t]) fail("m > d");
    }
    if (sum != value(s)) fail("charges do not add up");
    vector<long> need = q;
    auto cells = [&](int w) { vector<int> c(K, 0); window(w, [&](int a, int b) { c[tile(a, b)]++; }); return c; };
    auto fromBlock = [&](int x, int z, long amount) {
        if (s.used[z] || s.d[z] < 4) fail("payer without a dominated block");
        if (s.d[z] == 4 && s.m[z] > 3) fail("Step 4: d = 4 and m = 4");
        if (!blocks.insert({z, s.first[x]}).second) fail("Step 3: a block pays two tiles");
        if (type(z) == 'T' && amount > 13) fail("claim on T");
        if (type(z) == 'E' && amount > 22) fail("claim on E");
        if ((type(z) == 'P' || type(z) == 'Q') && amount > 14) fail("claim on P or Q");
        q[z] -= amount; q[x] += amount; claims++;
    };
    // Rule 2 first, because the P and Q tiles pay here
    for (int x = 0; x < K; x++) if (!s.used[x] && type(x) == 'E' && q[x] < 0) {
        if (s.m[x] != s.d[x] || s.d[x] > 3) fail("bad E tile");
        auto c = cells(s.first[x]);
        if (c[x] != 1) fail("Step 1");
        int y = -1; vector<int> two;
        for (int t = 0; t < K; t++) { if (c[t] == 4) y = t; if (c[t] == 2) two.push_back(t); }
        if (y < 0 || two.size() != 2 || type(y) != 'T') fail("Step 1");
        if (!s.used[y]) { fromBlock(x, y, -q[x]); continue; }
        for (int t : two) {
            if (s.used[t] || s.d[t] < 3) fail("Step 5: d < 3");
            // the whole side of t that faces y must be dominated
            for (int i = 0; i < 3; i++) {
                int a = t / k * 3, b = t % k * 3;
                if (t / k == y / k) { a += i; b += (y % k < t % k) ? 0 : 2; } else { b += i; a += (y / k < t / k) ? 0 : 2; }
                if (!s.dom[a * n + b]) fail("Step 5: side not dominated");
            }
            q[t] -= 7; q[x] += 7; sides[t]++; sideClaims++;
        }
        if (q[x] < 0) fail("E tile not paid");
    }
    for (int t = 0; t < K; t++) {
        if (sides[t] > 2) fail("three side claims");
        if (sides[t] == 2 && s.d[t] == 3 && s.m[t] >= 2) fail("Step 6");
    }
    // Rules 1 and 3
    for (int x = 0; x < K; x++) if (!s.used[x] && type(x) != 'E' && need[x] < 0) {
        auto c = cells(s.first[x]);
        if (type(x) == 'T' ? c[x] > 2 : c[x] != 1) fail("Step 1 or 2");
        int z = -1;
        for (int t = 0; t < K; t++) if (c[t] == 4) z = t;
        if (z < 0 || type(z) == 'T') fail("Step 2");
        fromBlock(x, z, type(x) != 'T' && s.d[x] == 3 ? 14 : -need[x]);
    }
    for (int t = 0; t < K; t++) if (q[t] < 0) fail("negative charge at the end");
    if (value(s) < 0) fail("5W < 14r + 9h");
}

static vector<int> cleanT(const State &s) {
    vector<int> v;
    for (int t = 0; t < K; t++) if (type(t) == 'T' && !s.used[t] && !s.d[t]) v.push_back(t);
    return v;
}
static bool over(const State &s) { return find(s.dom.begin(), s.dom.end(), 0) == s.dom.end(); }
static long phi(const State &s) { long p = 0; for (int t = 0; t < K; t++) if (!s.used[t]) p += 1L << s.d[t]; return p; }
static long bound() { return (2L * 1280 * K - 5 * K - 9 * N) / 1280; }   // floor(2K - (5K+9N)/1280)

// Sum of the negative charges after the move c: a Staller who wants as many claims as possible.
static long badness(const State &s, int c) {
    auto v = hits(s, c);
    int best = 0; for (auto &p : v) best = max(best, p.second);
    long sum = 0; bool given = false;
    for (auto &p : v) {
        int t = p.first, d = s.d[t], m = s.m[t];
        auto charge = [&](int dd, int mm) { return min(0L, 5 * ((1L << dd) - 1) - 14 * mm - (type(t) == 'T' && dd ? 9 : 0)); };
        int extra = (!given && p.second == best) ? 1 : 0; if (extra) given = true;
        sum += charge(d + p.second, m + extra) - charge(d, m);
    }
    return sum;
}

static int chooseStaller(const State &s, int mode, bool phase1) {
    if (mode == 4) mode = rnd(10) < 6 ? 1 : rnd(4);
    vector<pair<long,int>> o;
    for (int c = 0; c < n * n; c++) {
        long g = change(s, c);
        if (g == -1000) continue;
        if (!phase1) { g = 0; for (auto &p : hits(s, c)) g += (1L << (s.d[p.first] + p.second)) - (1L << s.d[p.first]); }
        else if (mode == 3) g = badness(s, c) + rnd(6);
        o.push_back({g * 1024 + rnd(1024), c});
    }
    if (mode == 0) return o[rnd(o.size())].second;
    sort(o.begin(), o.end());
    if (mode != 2 || !phase1) return o[0].second;
    // look-ahead: the best few moves, each followed by the best second move
    long best = 1L << 60; int arg = o[0].second;
    for (size_t i = 0; i < o.size() && i < 12; i++) {
        State a = s; long g = change(s, o[i].second);
        staller(a, o[i].second);
        long g2 = 1L << 50;
        for (int c = 0; c < n * n; c++) { long x = change(a, c); if (x != -1000) g2 = min(g2, x); }
        long tot = (g + g2) * 1024 + rnd(1024);
        if (tot < best) { best = tot; arg = o[i].second; }
    }
    return arg;
}

static long positions = 0, least = 1L << 40;
static void exhaust(const State &s, int left) {
    if (!left) return;
    for (int t : cleanT(s)) {
        State a = s; dominator(a, t);
        for (int c = 0; c < n * n; c++) {
            if (hits(a, c).empty()) continue;
            State b = a; staller(b, c); discharge(b); positions++; least = min(least, value(b));
            exhaust(b, left - 1);
        }
    }
}

int main(int argc, char **argv) {
    if (argc < 4) return 2;
    string what = argv[1];
    k = atoi(argv[2]); n = 3 * k; K = k * k; N = ((k + 1) / 2) * ((k + 1) / 2);
    if (what == "exhaust") {
        exhaust(start(), atoi(argv[3]));
        printf("k=%d, all lines of %s rounds: %ld positions, least 5W-14r-9h = %ld\n", k, argv[3], positions, least);
        printf("   claims through a block %ld, at a side %ld\n", claims, sideClaims);
        return 0;
    }
    rng.seed(atoi(argv[3]));
    long leastPhi = 1L << 40; int longest = 0;
    if (what == "games") {
        int games = atoi(argv[4]), mode = atoi(argv[5]);
        for (int g = 0; g < games; g++) {
            State s = start(); int moves = 0; bool phase1 = true;
            while (true) {
                auto C = cleanT(s);
                if (phase1 && C.empty()) {
                    phase1 = false;
                    if (s.r + s.h != N) fail("end of phase 1");
                    if (5 * phi(s) < 5 * K + 9 * N) fail("Phi at the end of phase 1");
                    leastPhi = min(leastPhi, phi(s));
                }
                long before = phi(s);
                if (phase1) dominator(s, C[rnd(C.size())]);
                else {
                    int t = -1, cnt = 0;    // a lightest unused tile
                    for (int u = 0; u < K; u++) if (!s.used[u]) {
                        if (t < 0 || s.d[u] < s.d[t]) { t = u; cnt = 1; } else if (s.d[u] == s.d[t] && rnd(++cnt) == 0) t = u;
                    }
                    if (s.d[t] == 9) fail("no legal move");
                    dominator(s, t);
                }
                moves++;
                if (over(s)) break;
                staller(s, chooseStaller(s, mode, phase1)); moves++;
                if (phi(s) < before) fail("Phi fell");
                if (phase1) { discharge(s); positions++; least = min(least, value(s)); }
                if (over(s)) break;
            }
            longest = max(longest, moves);
            if (moves > bound()) fail("game longer than the bound");
        }
        printf("k=%d, %s Staller: %d games, %ld positions, least 5W-14r-9h = %ld, least Phi after phase 1 = %ld (proved: %.1f), longest game %d (proved: %ld)\n",
               k, mode == 0 ? "random" : mode == 1 ? "greedy" : mode == 2 ? "look-ahead" : mode == 3 ? "provoking" : "mixed", games, positions, least, leastPhi, K + 1.8 * N, longest, bound());
    } else {                                // beam: both players work for a small value of 5W-14r-9h
        int width = atoi(argv[4]), rounds = 0;
        vector<State> beam{start()};
        while (true) {
            struct O { long v; int i, t, c; };
            vector<O> o;
            for (int i = 0; i < (int)beam.size(); i++) {
                auto C = cleanT(beam[i]);
                if (C.empty()) { leastPhi = min(leastPhi, phi(beam[i])); continue; }
                for (int i = (int)C.size() - 1; i > 0; i--) swap(C[i], C[rnd(i + 1)]);
                if (C.size() > 3) C.resize(3);
                for (int t : C) {
                    State a = beam[i]; dominator(a, t);
                    for (int c = 0; c < n * n; c++) { long g = change(a, c); if (g != -1000 && g < 200) o.push_back({(value(a) + g) * 64 + rnd(64), i, t, c}); }
                }
            }
            if (o.empty()) break;
            stable_sort(o.begin(), o.end(), [](const O &x, const O &y) { return x.v < y.v; });
            vector<State> next; set<vector<unsigned char>> seen;
            for (auto &x : o) {
                if ((int)next.size() >= width) break;
                State s = beam[x.i]; dominator(s, x.t); staller(s, x.c);
                if (!seen.insert(s.dom).second) continue;
                discharge(s); positions++; least = min(least, value(s)); next.push_back(s);
            }
            beam = next; rounds++;
        }
        if (5 * leastPhi < 5 * K + 9 * N) fail("Phi at the end of phase 1");
        printf("k=%d, beam of width %d: %d rounds, %ld positions, least 5W-14r-9h = %ld, least Phi after phase 1 = %ld (proved: %.1f)\n", k, width, rounds, positions, least, leastPhi, K + 1.8 * N);
    }
    printf("   claims through a block %ld, at a side %ld\n", claims, sideClaims);
}
