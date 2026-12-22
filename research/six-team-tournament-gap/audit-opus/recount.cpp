// Audit recount, written from the definitions in arXiv:1401.6049 (sections 2, 4, 7).
// Shares no code with check.cpp / search.cpp. Modes:
//   paper            every schedule (all 120 first days, no symmetry) whose cut vector for the
//                    order t1..t6 lies in S1..S7, found by pruned search; prints itineraries
//   count            unpruned leaf count for each of the 120 first days
//   orbits F OUT     fixed first day F: raw vectors -> canonical words (min over all 720) + counts
//   profiles ORB     all 5-cut profiles over all 720 orders of every orbit; minimal ones
//   eval ORB LIB     stdin metrics (15 ints each): X, X* and number of orbit/library words attaining them
//   canon            stdin 15-digit words -> canonical words
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <string>
#include <vector>
#include <map>
#include <algorithm>
#include <thread>
#include <iostream>
typedef uint64_t u64;
struct Day { int opp[6]; int at[6]; };
static std::vector<Day> D;
static int E[6][6], P[720][6];
static void mk(Day d, int used) {
  int a = 0; while (a < 6 && (used >> a & 1)) a++;
  if (a == 6) { D.push_back(d); return; }
  for (int b = a + 1; b < 6; b++) if (!(used >> b & 1))
    for (int s = 0; s < 2; s++) {
      Day e = d; int h = s ? b : a;
      e.opp[a] = b; e.opp[b] = a; e.at[a] = e.at[b] = h;
      mk(e, used | 1 << a | 1 << b);
    }
}
// Theorem 1: S + 2 min{d2+d4, d1+d4, d3+d4, 3d4, d2+d5, d2+d3, 3d2}, S = (14,16,20,16,14)
static const int S7[7][5] = {{14,18,20,18,14},{16,16,20,18,14},{14,16,22,18,14},{14,16,20,22,14},
                             {14,18,20,16,16},{14,18,22,16,14},{14,22,20,16,14}};
struct Search {
  bool done[6][6]; int seq[10]; int run[11][6]; int mode; u64 leaves = 0;
  int cut[11][5];
  void (*leaf)(Search&, void*); void* ctx;
  void init() { memset(done, 0, sizeof done); memset(run, 0, sizeof run); memset(cut, 0, sizeof cut); }
  // run>0 consecutive home, run<0 consecutive away, after r days
  bool put(int r, int j) {
    const Day& d = D[j];
    for (int i = 0; i < 6; i++) if (d.at[i] != i && done[d.at[i]][i]) return false; // each-venue (fast reject)
    for (int i = 0; i < 6; i++) {
      if (r && D[seq[r-1]].opp[i] == d.opp[i]) return false;          // no-repeat
      bool home = d.at[i] == i;
      if (!home && done[d.at[i]][i]) return false;                    // each-venue
      int q = home ? (run[r][i] > 0 ? run[r][i] + 1 : 1) : (run[r][i] < 0 ? run[r][i] - 1 : -1);
      if (q > 3 || q < -3) return false;                              // at-most-three
      run[r+1][i] = q;
    }
    if (mode == 1) {
      for (int k = 0; k < 5; k++) cut[r+1][k] = cut[r][k];
      for (int i = 0; i < 6; i++) {
        int a = r ? D[seq[r-1]].at[i] : i, b = d.at[i];
        if (a > b) std::swap(a, b);
        for (int k = a; k < b; k++) cut[r+1][k]++;
      }
      if (r == 9) for (int i = 0; i < 6; i++) for (int k = 0; k < 5; k++) if ((d.at[i] <= k) != (i <= k)) cut[10][k]++;
      bool any = false;                       // partial cut counts must still fit under one of the seven
      for (auto& q : S7) { bool ok = true; for (int k = 0; k < 5; k++) if (cut[r+1][k] > q[k]) ok = false; any |= ok; }
      if (!any) return false;
    }
    return true;
  }
  void go(int r) {
    if (r == 10) { leaves++; if (leaf) leaf(*this, ctx); return; }
    for (int j = 0; j < 120; j++) if (put(r, j)) step(r, j);
  }
  void step(int r, int j) {
    seq[r] = j; const Day& d = D[j];
    for (int i = 0; i < 6; i++) if (d.at[i] != i) done[d.at[i]][i] = true;
    go(r + 1);
    for (int i = 0; i < 6; i++) if (d.at[i] != i) done[d.at[i]][i] = false;
  }
  void vec(int* v) {
    for (int e = 0; e < 15; e++) v[e] = 0;
    for (int i = 0; i < 6; i++) {
      int c = i;
      for (int r = 0; r <= 10; r++) { int y = r < 10 ? D[seq[r]].at[i] : i; if (y != c) v[E[c][y]]++; c = y; }
    }
  }
};
static u64 pack(const int* v) { u64 z = 0; for (int e = 0; e < 15; e++) { if (v[e] > 15) abort(); z = z << 4 | v[e]; } return z; }
static u64 canon(u64 k) {
  int w[6][6];
  for (int i = 0, e = 0; i < 6; i++) for (int j = i + 1; j < 6; j++, e++) w[i][j] = w[j][i] = k >> (4 * (14 - e)) & 15;
  int best[15]; for (int& x : best) x = 99;
  for (auto& p : P) {
    int e = 0; bool less = false, stop = false; int cur[15];
    for (int i = 0; i < 6 && !stop; i++) for (int j = i + 1; j < 6; j++, e++) {
      int x = w[p[i]][p[j]]; cur[e] = x;
      if (!less) { if (x > best[e]) { stop = true; break; } if (x < best[e]) less = true; }
    }
    if (!stop && less) memcpy(best, cur, sizeof cur);
  }
  return pack(best);
}
static std::string str(u64 k) { std::string s(15, '0'); for (int e = 14; e >= 0; e--) { s[e] = '0' + (k & 15); k >>= 4; } return s; }
struct Table { std::vector<u64> key; std::vector<uint32_t> cnt; u64 mask, n = 0;
  Table(int b) : key(1ull << b, ~0ull), cnt(1ull << b, 0), mask((1ull << b) - 1) {}
  void add(u64 k) { u64 h = (k * 0x9E3779B97F4A7C15ull); h ^= h >> 29; h &= mask;
    while (key[h] != ~0ull && key[h] != k) h = (h + 1) & mask;
    if (key[h] == ~0ull) { key[h] = k; if (++n * 10 > 9 * (mask + 1)) abort(); } cnt[h]++; } };
int main(int c, char** a) {
  int e = 0; for (int i = 0; i < 6; i++) for (int j = i + 1; j < 6; j++) E[i][j] = E[j][i] = e++;
  int p[6] = {0,1,2,3,4,5}, n = 0; do memcpy(P[n++], p, sizeof p); while (std::next_permutation(p, p + 6));
  mk(Day{}, 0); if (D.size() != 120) abort();
  std::string m = a[1];
  if (m == "paper") {
    Search s; s.init(); s.mode = 1; s.ctx = 0;
    s.leaf = [](Search& s, void*) {
      const int* cu = s.cut[10]; bool in = false;
      for (auto& q : S7) in |= std::equal(q, q + 5, cu);
      if (!in) { fprintf(stderr, "strictly below one of the seven, not equal: %d,%d,%d,%d,%d\n", cu[0], cu[1], cu[2], cu[3], cu[4]); return; }
      flockfile(stdout);
      printf("%d,%d,%d,%d,%d", cu[0], cu[1], cu[2], cu[3], cu[4]);
      for (int i = 0; i < 6; i++) { printf(" "); for (int r = 0; r < 10; r++) printf("%d", D[s.seq[r]].at[i]); }
      int v[15]; s.vec(v); printf(" %s\n", str(pack(v)).c_str());
      funlockfile(stdout);
    };
    auto leaf = s.leaf;
    std::vector<std::thread> t;             // split over the 120 first days
    for (int q = 0; q < 4; q++) t.emplace_back([&, q] { for (int f = q; f < 120; f += 4) {
      Search z; z.init(); z.mode = 1; z.ctx = 0; z.leaf = leaf; if (z.put(0, f)) z.step(0, f); } });
    for (auto& x : t) x.join();
  } else if (m == "count") {
    std::vector<u64> out(120); std::vector<std::thread> t;
    for (int q = 0; q < 4; q++) t.emplace_back([&, q] { for (int f = q; f < 120; f += 4) {
      Search s; s.init(); s.mode = 0; s.leaf = 0; s.put(0, f); s.step(0, f); out[f] = s.leaves; } });
    for (auto& x : t) x.join();
    u64 tot = 0; std::map<u64,int> h; for (u64 x : out) tot += x, h[x]++;
    for (auto [x, k] : h) printf("%d first days with %lu completions\n", k, x);
    printf("total schedules %lu\n", tot);
  } else if (m == "orbits") {
    Table T(26); Search s; s.init(); s.mode = 0; s.ctx = &T;
    s.leaf = [](Search& s, void* c) { int v[15]; s.vec(v); ((Table*)c)->add(pack(v)); };
    int f = atoi(a[2]); s.put(0, f); s.step(0, f);
    fprintf(stderr, "first day %d: completions %lu, distinct raw vectors %lu\n", f, s.leaves, T.n);
    std::vector<std::map<u64,u64>> part(4); std::vector<std::thread> t;
    for (int q = 0; q < 4; q++) t.emplace_back([&, q] { std::map<u64,u64>& M = part[q];
      for (u64 i = q; i <= T.mask; i += 4) if (T.cnt[i]) M[canon(T.key[i])] += T.cnt[i]; });
    for (auto& x : t) x.join();
    std::map<u64,u64> M; for (auto& q : part) for (auto [k, v] : q) M[k] += v;
    FILE* o = fopen(a[3], "w"); u64 tot = 0; for (auto [k, v] : M) { fprintf(o, "%s %lu\n", str(k).c_str(), v); tot += v; } fclose(o);
    fprintf(stderr, "orbits %zu, schedules %lu\n", M.size(), tot);
  } else if (m == "profiles") {
    std::map<std::vector<int>, u64> pr; FILE* f = fopen(a[2], "r"); char w[32]; unsigned long k;
    std::vector<char> seen(1 << 25);
    while (fscanf(f, "%31s %lu", w, &k) == 2) for (auto& p : P) {
      int cu[5] = {}, inv[6]; for (int i = 0; i < 6; i++) inv[p[i]] = i;
      for (int i = 0; i < 6; i++) for (int j = i + 1; j < 6; j++) {
        int x = inv[i], y = inv[j]; if (x > y) std::swap(x, y);
        for (int q = x; q < y; q++) cu[q] += w[E[i][j]] - '0'; }
      int z = 0; for (int q : cu) { if (q & 1 || q > 62) abort(); z = z * 32 + q / 2; } seen[z] = 1; }
    std::vector<std::vector<int>> L;
    for (int z = 0; z < 1 << 25; z++) if (seen[z]) L.push_back({z >> 20 << 1, (z >> 15 & 31) * 2, (z >> 10 & 31) * 2, (z >> 5 & 31) * 2, (z & 31) * 2});
    printf("distinct profiles %zu\n", L.size());
    for (auto& x : L) { bool dom = false; for (auto& y : L) if (x != y) { bool le = true; for (int q = 0; q < 5; q++) le &= y[q] <= x[q]; dom |= le; }
      if (!dom) printf("minimal %d %d %d %d %d\n", x[0], x[1], x[2], x[3], x[4]); }
    int G[7][5] = {{1,1,1,1,1},{1,1,1,1,1},{1,1,1,1,1},{3,3,3,1,3},{1,1,1,1,1},{1,1,1,1,1},{3,1,3,3,3}};
    for (int s = 0; s < 7; s++) { int mn = 1 << 30, me = 0; for (int q = 0; q < 5; q++) me += G[s][q] * S7[s][q];
      for (auto& x : L) { int v = 0; for (int q = 0; q < 5; q++) v += G[s][q] * x[q]; mn = std::min(mn, v); }
      printf("S%d on gaps %d%d%d%d%d costs %d, minimum over all profiles %d\n", s + 1, G[s][0], G[s][1], G[s][2], G[s][3], G[s][4], me, mn); }
  } else if (m == "eval") {
    std::vector<std::vector<int>> W[2];
    for (int q = 0; q < 2; q++) { FILE* f = fopen(a[2 + q], "r"); char l[64]; while (fgets(l, 64, f)) { std::vector<int> v; for (int i = 0; i < 15; i++) v.push_back(l[i] - '0'); W[q].push_back(v); } }
    int d[15];
    while (true) { for (int& x : d) if (!(std::cin >> x)) return 0;
      static int pd[720][15]; for (int g = 0; g < 720; g++) for (int i = 0; i < 6; i++) for (int j = i + 1; j < 6; j++) pd[g][E[i][j]] = d[E[P[g][i]][P[g][j]]];
      long mn[2]; int at[2];
      for (int q = 0; q < 2; q++) { long best[4]; int cnt[4]; std::vector<std::thread> t;
        for (int h = 0; h < 4; h++) t.emplace_back([&, h] { long b = 1l << 60; int c = 0;
          for (size_t i = h; i < W[q].size(); i += 4) { int lo = 1 << 30; for (auto& g : pd) { int s = 0; for (int e = 0; e < 15; e++) s += g[e] * W[q][i][e]; lo = std::min(lo, s); }
            if (lo < b) b = lo, c = 1; else if (lo == b) c++; } best[h] = b; cnt[h] = c; });
        for (auto& x : t) x.join(); mn[q] = *std::min_element(best, best + 4); at[q] = 0; for (int h = 0; h < 4; h++) if (best[h] == mn[q]) at[q] += cnt[h]; }
      printf("X %ld (%d orbits)  X* %ld (%d library words)  gap %.8f\n", mn[0], at[0], mn[1], at[1], double(mn[1] - mn[0]) / mn[0]); fflush(stdout); }
  } else if (m == "canon") {
    std::string s; while (std::cin >> s) { u64 z = 0; for (char ch : s) z = z << 4 | (ch - '0'); printf("%s\n", str(canon(z)).c_str()); }
  }
}
