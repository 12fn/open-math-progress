// Upper bound: every squarefree word over {0,1,2} whose partial sums are all positive has weight at most K = 166.
// The weight of a gap is 45*(legal) - 11. This is the finite computation behind Theorem 8 of the paper (Proposition 7).
//
// A word is normalised by renaming its letters in order of first appearance. A state is a normalised squarefree word y
// of length W. phi(y) is a bound for the total weight of the gaps that already have at least R letters on their left in
// the window (gaps numbered below R in y). The remaining gaps R..W-1 are always weighed inside the window.
//
//   phase 1  lists all normalised good words of length at most W (all partial sums positive)
//   phase 2  raises phi until nothing changes
//   phase 3  checks from scratch the three statements (a), (b), (c) used in the paper, without using phase 2's order
//
// usage: upper [P Q W R], default 45 11 200 100. Exit code 0 only if all statements hold.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
typedef string S;
static int P = 45, Q = 11, W = 200, R = 100;
static long LIMIT = 900;          // 20*P. Give up if phi exceeds this (the relaxation would not end)

static void need(bool ok, const char* what) { if (!ok) { printf("FAILED: %s\n", what); fflush(stdout); exit(1); } }

// does w end with a square?
static bool square_suffix(const S& w) {
    int n = w.size();
    for (int p = 1; 2 * p <= n; p++) if (!memcmp(&w[n - p], &w[n - 2 * p], p)) return true;
    return false;
}
// w squarefree, 1 <= g < |w|. Does inserting the third letter at gap g leave a squarefree word?
// A new square must contain the new letter, so for each half-length p it is enough to look at the run of
// positions j with v[j] = v[j+p] that contains g (new letter in the first half) or g-p (in the second half).
static bool legal(const S& w, int g) {
    static char v[1024];
    int n = w.size() + 1;
    memcpy(v, w.data(), g); v[g] = 3 - w[g - 1] - w[g]; memcpy(v + g + 1, w.data() + g, n - 1 - g);
    for (int p = 1; 2 * p <= n; p++)
        for (int j : {g, g - p}) {
            if (j < 0 || j + p >= n || v[j] != v[j + p]) continue;
            int a = j, b = j + 1;                              // run [a,b)
            while (b - a < p && b + p < n && v[b] == v[b + p]) b++;
            while (b - a < p && a > 0 && v[a - 1] == v[a - 1 + p]) a--;
            if (b - a >= p) return false;
        }
    return true;
}
static int weight(const S& w, int g) { return (legal(w, g) ? P : 0) - Q; }
static S normal(const S& w) {
    char m[3] = {9, 9, 9}, k = 0; S o = w;
    for (char& c : o) { if (m[(int)c] == 9) m[(int)c] = k++; c = m[(int)c]; }
    return o;
}
// start with s, add the weights of gaps from..|w|-1 of w. Are all these sums positive? The last one goes to total.
static bool positive(const S& w, int from, long s, long& total) {
    for (int g = from; g < (int)w.size(); g++) { s += weight(w, g); if (s <= 0) return false; }
    total = s; return true;
}
static long finished(const S& w) { long s = 0; for (int g = 1; g < R; g++) s += weight(w, g); return s; }

int main(int argc, char** argv) {
    if (argc == 5) { P = atoi(argv[1]); Q = atoi(argv[2]); W = atoi(argv[3]); R = atoi(argv[4]); }
    LIMIT = 20L * P;
    need(P > Q && Q > 0 && 2 < R && R < W && W < 1000, "parameters");

    // phase 1. Prefixes of good words are good, so it is enough to extend good words. 01 is the normalised start.
    vector<S> level = {S("\0\1", 2)}, first;
    long K1 = 0; size_t good = 0, widest = 0;
    for (int len = 2; len <= W; len++) {
        vector<S> next;
        size_t here = 0;
        for (const S& w : level) {
            long t;
            if (!positive(w, 1, 0, t)) continue;
            here++; K1 = max(K1, t);
            if (len == W) { first.push_back(w); continue; }
            for (char x = 0; x < 3; x++) { S u = w + x; if (!square_suffix(u)) next.push_back(u); }
        }
        good += here; widest = max(widest, here);
        level.swap(next);
    }
    printf("phase 1: %zu good words of length 2 to %d, at most %zu of one length, %zu of length %d, largest weight %ld\n",
           good, W, widest, first.size(), W, K1);
    fflush(stdout);

    // phase 2
    unordered_map<S, long> phi; vector<S> todo;
    for (const S& w : first) { phi[w] = finished(w); todo.push_back(w); }
    while (!todo.empty()) {
        S y = todo.back(); todo.pop_back(); long f = phi[y];
        for (char x = 0; x < 3; x++) {
            S u = y + x; if (square_suffix(u)) continue;
            long s = f + weight(u, R), t; S z = normal(u.substr(1));
            auto it = phi.find(z);
            if (s <= 0 || (it != phi.end() && it->second >= s) || !positive(z, R, s, t)) continue;
            if (s > LIMIT) { printf("no bound: phi exceeds %ld\n", LIMIT); return 1; }
            phi[z] = s; todo.push_back(z);
        }
    }
    // phase 3
    long K = K1; size_t moves = 0;
    for (const S& w : first) need(phi.count(w) && phi[w] >= finished(w), "(a)");
    for (const auto& e : phi) {
        long c = e.second; for (int g = R; g < W; g++) c += weight(e.first, g);
        K = max(K, c);                                                                       // (c)
        for (char x = 0; x < 3; x++) {
            S u = e.first + x; if (square_suffix(u)) continue;
            long s = e.second + weight(u, R), t; S z = normal(u.substr(1));
            if (s <= 0 || !positive(z, R, s, t)) continue;
            auto it = phi.find(z); moves++;
            need(it != phi.end() && it->second >= s, "(b)");
        }
    }
    printf("phase 3: P=%d Q=%d W=%d R=%d: %zu states, %zu moves, (a) and (b) hold, K = %ld\n", P, Q, W, R, phi.size(), moves, K);
    if (P == 45 && Q == 11) need(K == 166, "K = 166");
    return 0;
}
