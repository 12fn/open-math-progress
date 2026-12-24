// Exhaustive searches for short lost games. Tiles are written 1, 2, 3, ... for 2, 4, 8, ...; the weight of tile t is 2^(t-1),
// so the weight of a position is the number of tiles that have been dropped.
//
//   search forward M N        all positions, level by level from the empty board, until a lost one appears
//   search back M N W         starts at all lost boards of weight W and goes back in time, level by level
//   search back M N W game    the same, and prints a game if the empty board is reached
//   search blocks M N K       starts at the checkerboards (K = 0) or at the checkerboards with one 2 replaced by a 3 (K = 1);
//                             goes back through the last block of parallel slides only, and then through the block before it
//
// A state is a position directly after a slide. Positions that differ by a symmetry of the board are identified, except in "blocks".
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
typedef unsigned __int128 Key;
typedef vector<uint8_t> Board;
struct Hash { size_t operator()(Key k) const { uint64_t a = (uint64_t)k * 0x9E3779B97F4A7C15ull ^ (uint64_t)(k >> 64) * 0xC2B2AE3D27D4EB4Full; return a ^ a >> 29; } };
typedef unordered_set<Key, Hash> Level;

int M, N, bits;
Key pack(const Board& b) { Key k = 0; for (int i = M * N; i--;) k = k << bits | b[i]; return k; }
Board unpack(Key k) { Board b(M * N); for (auto& x : b) x = (int)(k & ((1 << bits) - 1)), k >>= bits; return b; }
Key canon(const Board& b) {
    Key best = ~(Key)0;
    Board c(M * N);
    for (int s = 0; s < (M == N ? 8 : 4); s++) {
        for (int i = 0; i < M; i++) for (int j = 0; j < N; j++) {
            int r = s & 1 ? M - 1 - i : i, q = s & 2 ? N - 1 - j : j;
            c[i * N + j] = s & 4 ? b[q * N + r] : b[r * N + q];
        }
        best = min(best, pack(c));
    }
    return best;
}
void print(const Board& b, const char* end) {
    for (int i = 0; i < M; i++) { for (int j = 0; j < N; j++) putchar(".123456789"[b[i * N + j]]); if (i < M - 1) putchar('/'); }
    fputs(end, stdout);
}
// one line, slide towards index 0
void slideLine(int* a, int n) {
    int out[32], k = 0; bool fresh = false;
    for (int i = 0; i < n; i++) if (a[i]) {
        if (k && !fresh && out[k - 1] == a[i]) { out[k - 1]++; fresh = true; } else { out[k++] = a[i]; fresh = false; }
    }
    for (int i = 0; i < n; i++) a[i] = i < k ? out[i] : 0;
}
// The board seen from the wall of a slide: rows are the lines of the slide, index 0 is at the wall. Slides: 0 L, 1 R, 2 U, 3 D.
int lines(int d) { return d < 2 ? M : N; }
int len(int d) { return d < 2 ? N : M; }
int cell(int d, int i, int j) { if (d & 1) j = len(d) - 1 - j; return d < 2 ? i * N + j : j * N + i; }
Board slide(const Board& b, int d) {
    Board c(b.size());
    int a[32];
    for (int i = 0; i < lines(d); i++) {
        for (int j = 0; j < len(d); j++) a[j] = b[cell(d, i, j)];
        slideLine(a, len(d));
        for (int j = 0; j < len(d); j++) c[cell(d, i, j)] = a[j];
    }
    return c;
}
bool lost(const Board& b) {
    for (int i = 0; i < M; i++) for (int j = 0; j < N; j++) {
        int x = b[i * N + j];
        if (!x || (j && b[i * N + j - 1] == x) || (i && b[(i - 1) * N + j] == x)) return false;
    }
    return true;
}
// Could b be the result of slide d? Tiles at the wall, no two neighbouring 1s in a line, no two equal neighbours in a full line.
bool afterSlide(const Board& b, int d) {
    for (int i = 0; i < lines(d); i++) {
        bool full = b[cell(d, i, len(d) - 1)] != 0;
        for (int j = 1; j < len(d); j++) {
            int x = b[cell(d, i, j - 1)], y = b[cell(d, i, j)];
            if ((!x && y) || (x == y && x && (x == 1 || full))) return false;
        }
    }
    return true;
}

// Going back one step: from B, reached by slide d, to all positions A after the slide before, A + one dropped 1 --slide d--> B.
// A was reached by some slide e, so A satisfies afterSlide(A, e). A is built line by line (lines of d).
struct Option { vector<uint8_t> a; int drop; };      // a line of A, and the cell of the dropped 1 in it, or -1
map<vector<int>, vector<Option>> optionCache[2];     // by the line of B, for lines of length N and of length M
const vector<Option>& options(const vector<int>& line, int which) {
    auto& cache = optionCache[which];
    if (cache.empty()) {                             // all lines with tiles <= 3
        int n = (int)line.size();
        vector<int> w(n, 0);
        while (true) {
            vector<int> s(w);
            slideLine(s.data(), n);
            auto& list = cache[s];
            Option o; o.a.assign(w.begin(), w.end()); o.drop = -1;
            list.push_back(o);
            for (int j = 0; j < n; j++) if (w[j] == 1) { o.a[j] = 0; o.drop = j; list.push_back(o); o.a[j] = 1; }
            int j = 0;
            while (j < n && w[j] == 3) w[j++] = 0;
            if (j == n) break;
            w[j]++;
        }
    }
    static const vector<Option> none;
    auto it = cache.find(line);
    return it == cache.end() ? none : it->second;
}
template <class F> struct Back {
    int d, e, R, C;                                  // e: the slide before, as seen from the wall of d: 0 same, 1 opposite, 2 up, 3 down
    vector<const vector<Option>*> opt;
    const Board* b; vector<vector<uint8_t>> rows; F f; long long made = 0;
    Back(F g) : f(g) {}
    void go(int r, bool dropped, bool moved) {
        if (r == R) {
            if (!dropped || !moved) return;
            if (e >= 2) for (int j = 0; j < C; j++) {
                bool full = true, equal = false;
                for (int i = 0; i < R; i++) { full &= rows[i][j] != 0; equal |= i && rows[i][j] == rows[i - 1][j]; }
                if (full && equal) return;
            }
            Board a(M * N);
            for (int i = 0; i < R; i++) for (int j = 0; j < C; j++) a[cell(d, i, j)] = rows[i][j];
            made++;
            f(a);
            return;
        }
        for (const Option& o : *opt[r]) {
            if (dropped && o.drop >= 0) continue;
            const auto& a = o.a;
            bool ok = true;
            if (e < 2) {
                bool full = true, equal = false;
                for (int j = 0; j < C; j++) {
                    full &= a[j] != 0;
                    if (j && a[j] && a[j] == a[j - 1]) { equal = true; ok &= a[j] != 1; }
                    if (j) ok &= e == 0 ? a[j - 1] || !a[j] : a[j] || !a[j - 1];
                }
                ok &= !(full && equal);
            } else if (r) {
                const auto& p = rows[r - 1];
                for (int j = 0; j < C && ok; j++) ok = !(p[j] == 1 && a[j] == 1) && (e == 2 ? p[j] || !a[j] : a[j] || !p[j]);
            }
            if (!ok) continue;
            bool mv = moved;
            for (int j = 0; j < C && !mv; j++) mv = (o.drop == j ? 1 : a[j]) != (*b)[cell(d, r, j)];
            rows[r] = a;
            go(r + 1, dropped || o.drop >= 0, mv);
        }
    }
    void run(const Board& B, int slideDir, int only = -1) {      // only = 0: slides parallel to d, 1: the other two
        d = slideDir; b = &B; R = lines(d); C = len(d);
        if (!afterSlide(B, d)) return;
        opt.assign(R, nullptr); rows.assign(R, {});
        for (int i = 0; i < R; i++) {
            vector<int> line(C);
            for (int j = 0; j < C; j++) line[j] = B[cell(d, i, j)];
            opt[i] = &options(line, d >= 2);
            if (opt[i]->empty()) return;
        }
        for (e = 0; e < 4; e++) if (only < 0 || (e >= 2) == (only == 1)) go(0, false, false);
    }
};
template <class F> Back<F> makeBack(F f) { return Back<F>(f); }

int weight(const Board& b) { int w = 0; for (int x : b) w += x ? 1 << (x - 1) : 0; return w; }
void lostBoards(Board& b, int i, int left, vector<Board>& out) {       // all lost boards of a given weight
    if (i == M * N) { if (!left) out.push_back(b); return; }
    for (int t = 1; (1 << (t - 1)) <= left; t++) {
        if ((i % N && b[i - 1] == t) || (i >= N && b[i - N] == t)) continue;
        int rest = left - (1 << (t - 1)), r = N - 1 - i % N, full = M - 1 - i / N;
        int need = r / 2 * 3 + r % 2 + full * (N / 2 * 3 + N % 2);     // two neighbours have weight at least 3
        if (rest < need) continue;
        if (t > 3) { puts("a lost board of this weight can have a tile above 3: not supported"); exit(2); }
        b[i] = t;
        lostBoards(b, i + 1, rest, out);
    }
    b[i] = 0;
}
bool couldBeAfterSlide(const Board& b) { for (int d = 0; d < 4; d++) if (afterSlide(b, d)) return true; return false; }

int forwardSearch() {
    bits = 4;
    Level now; now.insert(0);
    size_t total = 1, largest = 1;
    for (int k = 1;; k++) {
        Level next;
        Key end = ~(Key)0;                           // a lost board, the smallest one, so that the output does not depend on the library
        for (Key key : now) {
            Board b = unpack(key);
            for (int i = 0; i < M * N; i++) if (!b[i]) {
                b[i] = 1;
                if (lost(b)) end = min(end, canon(b));
                if (!~end) for (int d = 0; d < 4; d++) { Board c = slide(b, d); if (c != b) next.insert(canon(c)); }
                b[i] = 0;
            }
        }
        if (~end) {
            printf("forward %dx%d: shortest lost game %d drops, for example ", M, N, k); print(unpack(end), "");
            printf(" (%zu positions, largest level %zu)\n", total, largest);
            return 0;
        }
        now.swap(next);
        total += now.size(); largest = max(largest, now.size());
        if (now.size() > 40000000) { printf("forward %dx%d: too many positions after %d drops\n", M, N, k); return 1; }
    }
}

int backSearch(int W, bool game) {
    bits = 2;
    vector<Board> all; Board b(M * N);
    lostBoards(b, 0, W, all);
    vector<Level> level(W + 1);
    set<Key> classes;
    for (Board& t : all) if (classes.insert(canon(t)).second)
        for (auto& x : t) if (x == 1) { x = 0; if (couldBeAfterSlide(t)) level[W - 1].insert(canon(t)); x = 1; }
    printf("back %dx%d weight %d: %zu lost boards up to symmetry", M, N, W, classes.size());
    size_t total = 0; int w = W - 1;
    for (; w > 0 && !level[w].empty(); w--) {
        total += level[w].size();
        if (level[w].size() > 60000000) { printf(", too many positions at weight %d\n", w); return 1; }
        auto back = makeBack([&](const Board& a) { level[w - 1].insert(canon(a)); });
        for (Key k : level[w]) { Board c = unpack(k); for (int d = 0; d < 4; d++) back.run(c, d); }
        if (!game) Level().swap(level[w]);
    }
    if (level[w].empty()) {
        if (classes.empty()) puts(", so nothing to do: NOT POSSIBLE");
        else printf(", all lines of play die at weight %d: NOT POSSIBLE (%zu positions)\n", w + 1, total);
        return 0;
    }
    printf(", the empty board is reached: POSSIBLE (%zu positions)\n", total);
    if (!game) return 0;
    Board c(M * N);                                  // play forward inside the levels
    printf("game %d %d:", M, N);
    for (w = 1; w < W; w++) {
        bool found = false;
        for (int i = 0; i < M * N && !found; i++) if (!c[i]) {
            c[i] = 1;
            for (int d = 0; d < 4 && !found; d++) {
                Board s = slide(c, d);
                if (s != c && level[w].count(canon(s))) { printf(" (%d,%d)%c", i / N, i % N, "LRUD"[d]); c = s; found = true; }
            }
            if (!found) c[i] = 0;
        }
        if (!found) { puts(" INTERNAL ERROR"); return 1; }
    }
    for (int i = 0; i < M * N; i++) if (!c[i]) { c[i] = 1; if (lost(c)) { printf(" (%d,%d)\n", i / N, i % N); return 0; } c[i] = 0; }
    puts(" INTERNAL ERROR");
    return 1;
}

int blockSearch(int three) {
    bits = 2;
    // The last slide is vertical. first: positions P just before the last block; second: positions before the block of horizontal slides.
    Level seen, first, seen2, second;
    vector<Key> todo;
    auto add = [&](const Board& a, Level& s) { Key k = pack(a); if (s.insert(k).second) todo.push_back(k); };
    for (int p = 0; p < 2; p++) for (int q = three ? 0 : -1; q < (three ? M * N : 0); q++) {
        Board t(M * N);
        for (int i = 0; i < M * N; i++) t[i] = (i / N + i % N + p) % 2 ? 2 : 1;
        if (three) { if (t[q] != 2) continue; t[q] = 3; }
        for (auto& x : t) if (x == 1) { x = 0; if (afterSlide(t, 2) || afterSlide(t, 3)) add(t, seen); x = 1; }
    }
    auto run = [&](bool vertical, Level& s, Level& out) {
        auto inside = makeBack([&](const Board& a) { add(a, s); });
        auto across = makeBack([&](const Board& a) { out.insert(pack(a)); });
        while (!todo.empty()) {
            Board c = unpack(todo.back()); todo.pop_back();
            for (int d = vertical ? 2 : 0; d < (vertical ? 4 : 2); d++) { inside.run(c, d, 0); across.run(c, d, 1); }
        }
    };
    run(true, seen, first);
    // keep one position for each pair of mirror images
    set<string> shown;
    for (Key k : first) {
        Board a = unpack(k); string best;
        for (int s = 0; s < 4; s++) {
            string z;
            for (int i = 0; i < M; i++) { for (int j = 0; j < N; j++) z += ".123"[a[(s & 1 ? M - 1 - i : i) * N + (s & 2 ? N - 1 - j : j)]]; if (i < M - 1) z += '/'; }
            if (best.empty() || z < best) best = z;
        }
        shown.insert(best);
    }
    printf("blocks %dx%d %s: %zu positions before the last block of vertical slides", M, N, three ? "one 2 -> 3" : "checkerboard", shown.size());
    for (Key k : first) add(unpack(k), seen2);
    run(false, seen2, second);
    printf(", %zu before the block of horizontal slides\n", second.size());
    for (auto& z : shown) printf("  %s\n", z.c_str());
    return 0;
}

int main(int c, char** v) {
    if (c < 4) return 2;
    M = atoi(v[2]); N = atoi(v[3]);
    if (!strcmp(v[1], "forward")) return forwardSearch();
    if (!strcmp(v[1], "back") && c >= 5) return backSearch(atoi(v[4]), c > 5);
    if (!strcmp(v[1], "blocks") && c >= 5) return blockSearch(atoi(v[4]));
    return 2;
}
