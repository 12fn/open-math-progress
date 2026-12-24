// Exhaustive check of small sizes, from the definitions. Uses nothing from the proof and nothing from switches.py.
// usage: exhaustive P Q [search] [plant]
// Lists all difference matrices M (entries -1, 0, 1, zero row and column sums) whose partial sums T are >= 0: condition (i).
// For every M and every start A with A and A + M binary it decides whether A + M can be reached from A by switches 01/10 -> 10/01.
//   table:  the reachable starts are found from those of M minus one switch (all moves).
//   search: a second way for sizes up to 20 entries. From every 0-1 matrix, search forward through all switches; T is not used.
// Condition (ii) is tested as written: every connected component of every level set has a connected complement.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>
typedef uint64_t u64;
typedef uint32_t u32;
int P, Q, N, plant = 0;
struct State { std::string T; u32 one, zero; int sum; bool ii; std::vector<u64> good; u64 count; };
std::vector<State> S;
std::unordered_map<std::string, int> number;

int bit(int r, int c) { return r * Q + c; }
int at(const std::string &T, int i, int k) { return i < 0 || k < 0 || i >= P - 1 || k >= Q - 1 ? 0 : T[i * (Q - 1) + k]; }
int entry(const std::string &T, int r, int c) { return at(T, r, c) + at(T, r - 1, c - 1) - at(T, r, c - 1) - at(T, r - 1, c); }

// cells reachable through edges from the cell z of a (P+1) x (Q+1) board (with a rim) inside the set in
std::vector<char> flood(const std::vector<char> &in, int z) {
    int H = P + 1, W = Q + 1;
    std::vector<char> seen(H * W, 0);
    std::vector<int> stack(1, z);
    seen[z] = 1;
    while (!stack.empty()) {
        int a = stack.back(); stack.pop_back();
        int r = a / W, c = a % W;
        int next[4] = {r ? a - W : -1, r < H - 1 ? a + W : -1, c ? a - 1 : -1, c < W - 1 ? a + 1 : -1};
        for (int b : next) if (b >= 0 && in[b] && !seen[b]) { seen[b] = 1; stack.push_back(b); }
    }
    return seen;
}
bool condition_ii(const std::string &T) {
    int H = P + 1, W = Q + 1, top = *std::max_element(T.begin(), T.end());
    if (plant == 1) top = std::min(top, 0);                     // planted error: no level is looked at
    for (int level = 1; level <= top; level++) {
        std::vector<char> in(H * W), done(H * W, 0);
        for (int a = 0; a < H * W; a++) in[a] = at(T, a / W - 1, a % W - 1) >= level;
        for (int a = 0; a < H * W; a++) if (in[a] && !done[a]) {
            std::vector<char> K = flood(in, a), rest(H * W);
            for (int b = 0; b < H * W; b++) { rest[b] = !K[b]; done[b] |= K[b]; }
            if (flood(rest, 0) != rest) return false;
        }
    }
    return true;
}
void list(std::string &T, int n) {
    if (n == (P - 1) * (Q - 1)) {
        State s; s.T = T; s.one = s.zero = 0; s.sum = 0; s.count = 0;
        for (int r = 0; r < P; r++) for (int c = 0; c < Q; c++) {
            int m = entry(T, r, c);
            if (m > 1 || m < -1) return;
            if (m == 1) s.zero |= 1u << bit(r, c);
            if (m == -1) s.one |= 1u << bit(r, c);
        }
        for (char t : T) s.sum += t;
        s.ii = condition_ii(T);
        S.push_back(s);
        return;
    }
    int i = n / (Q - 1), k = n % (Q - 1), rest = at(T, i - 1, k - 1) - at(T, i, k - 1) - at(T, i - 1, k);
    for (int m = -1; m <= 1; m++) if (m - rest >= 0) { T[n] = (char)(m - rest); list(T, n + 1); }
    T[n] = 0;
}
u32 all_entries() { return (u32)(((u64)1 << N) - 1); }
void table() {
    std::vector<u32> part(4 * 256);
    for (State &s : S) {
        u32 fixed = s.one | s.zero, free_ = all_entries() & ~fixed;
        u64 size = (u64)1 << __builtin_popcount(free_);
        s.good.assign((size + 63) / 64, 0);
        if (s.sum == 0) { std::fill(s.good.begin(), s.good.end(), ~(u64)0); s.count = size; continue; }
        for (int i = 0; i < P; i++) for (int j = i + 1; j < P; j++) for (int k = 0; k < Q; k++) for (int l = k + 1; l < Q; l++) {
            if (s.count == size) continue;
            if (plant == 2 && j - i == P - 1) continue;         // planted error: some switches are forgotten
            u32 need0 = 1u << bit(i, k) | 1u << bit(j, l), need1 = 1u << bit(i, l) | 1u << bit(j, k);
            if ((need0 & s.one) || (need1 & s.zero)) continue;
            std::string T = s.T;
            bool ok = true;
            for (int a = i; a < j; a++) for (int b = k; b < l; b++) if (--T[a * (Q - 1) + b] < 0) ok = false;
            if (!ok) continue;
            auto it = number.find(T);
            if (it == number.end()) { printf("a matrix is missing\n"); exit(1); }
            const State &d = S[it->second];
            u32 dfree = all_entries() & ~(d.one | d.zero);
            for (int byte = 0, before = 0; byte < 4; byte++) {  // the number of a start among the starts of d
                u32 m = dfree >> (8 * byte) & 255;
                for (u32 v = 0; v < 256; v++) {
                    u32 x = 0; int n = before;
                    for (int b = 0; b < 8; b++) if (m >> b & 1) x |= (v >> b & 1u) << n++;
                    part[256 * byte + v] = x;
                }
                before += __builtin_popcount(m);
            }
            u32 v = 0;
            for (u64 w = 0; w < size; w++, v = (v - free_) & free_) {
                if (s.good[w >> 6] >> (w & 63) & 1) continue;
                u32 A = s.one | v;
                if ((A & need1) != need1 || (A & need0)) continue;
                u32 B = A ^ need0 ^ need1;
                u32 x = part[B & 255] | part[256 + (B >> 8 & 255)] | part[512 + (B >> 16 & 255)] | part[768 + (B >> 24)];
                if (d.good[x >> 6] >> (x & 63) & 1) { s.good[w >> 6] |= (u64)1 << (w & 63); s.count++; }
            }
        }
    }
}
void search() {
    std::unordered_map<u64, u64> reached;                       // (entries that go up, entries that go down) -> number of starts
    std::vector<u32> stamp((size_t)1 << N, 0), queue;
    std::vector<std::pair<u32, u32>> moves;
    for (int i = 0; i < P; i++) for (int j = i + 1; j < P; j++) for (int k = 0; k < Q; k++) for (int l = k + 1; l < Q; l++)
        moves.push_back({1u << bit(i, l) | 1u << bit(j, k), 1u << bit(i, k) | 1u << bit(j, l)});
    for (u32 A = 0; A <= all_entries(); A++) {
        queue.assign(1, A);
        stamp[A] = A + 1;
        for (size_t n = 0; n < queue.size(); n++) {
            u32 B = queue[n];
            reached[(u64)(B & ~A) << 32 | (A & ~B)]++;
            for (auto &m : moves) if ((B & m.first) == m.first && !(B & m.second)) {
                u32 C = B ^ m.first ^ m.second;
                if (stamp[C] != A + 1) { stamp[C] = A + 1; queue.push_back(C); }
            }
        }
    }
    size_t used = 0;
    for (State &s : S) {
        auto it = reached.find((u64)s.zero << 32 | s.one);
        s.count = it == reached.end() ? 0 : it->second;
        used += it != reached.end();
    }
    if (used != reached.size()) { printf("a pair is connected although (i) fails\n"); exit(1); }
}
int main(int argc, char **argv) {
    if (argc < 3) return 2;
    P = atoi(argv[1]); Q = atoi(argv[2]); N = P * Q;
    bool forward = argc > 3 && !strcmp(argv[3], "search");
    if (argc > 4) plant = atoi(argv[4]);
    if (P < 2 || Q < 2 || N > (forward ? 20 : 25)) return 2;
    std::string T((P - 1) * (Q - 1), 0);
    list(T, 0);
    std::sort(S.begin(), S.end(), [](const State &a, const State &b) { return a.sum != b.sum ? a.sum < b.sum : a.T < b.T; });
    for (size_t n = 0; n < S.size(); n++) number[S[n].T] = (int)n;
    if (forward) search(); else table();
    u64 pairs = 0; long yes = 0, yes_fail = 0, no = 0, no_all = 0;
    std::string example;
    for (State &s : S) {
        u64 size = (u64)1 << (N - __builtin_popcount(s.one | s.zero));
        pairs += size;
        bool all = s.count == size;
        if (s.ii) { yes++; yes_fail += !all; } else { no++; no_all += all; }
        std::string t;
        for (int i = 0; i < P - 1; i++) { if (i) t += "/"; for (int k = 0; k < Q - 1; k++) t += (char)('0' + s.T[i * (Q - 1) + k]); }
        if (t == "111/101/111" || t == "0111/1101/0111" || t == "12221/12121/12221") {
            char line[200];
            snprintf(line, sizeof line, "   T = %s: %llu of %llu starts reach the target\n", t.c_str(), (unsigned long long)s.count, (unsigned long long)size);
            example += line;
        }
    }
    printf("%d x %d %s: %zu matrices M with (i), %llu pairs; (ii) holds for %ld, some start fails for %ld of them; (ii) fails for %ld, all starts succeed for %ld of them\n%s",
           P, Q, forward ? "search" : "table", S.size(), (unsigned long long)pairs, yes, yes_fail, no, no_all, example.c_str());
    return 0;
}
