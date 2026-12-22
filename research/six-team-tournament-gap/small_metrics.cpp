// The three-pairs example, and every six-city metric with distances 1 and 2.
// Written for this page. Shares no code with check.cpp, search.cpp or the referee's programs.
//
// 1. Lists the leg counts of every legal six-team schedule whose first day is 1@0, 3@2, 5@4.
//    Every legal schedule is a relabeling of one of these.
// 2. Finds the line-optimal schedules from the cut counts, using only the definition:
//    optimal for some order of the cities on a line with positive gaps.
// 3. For all 2^15 ways to give the 15 pairs distance 1 or 2, takes the least travel over
//    all schedules and over the line-optimal ones. All relabelings are included.
// 4. Checks the schedule in three-pairs.txt, and runs the one-order procedure of
//    Section 6 of the 2012 paper on that paper's example.
//
// usage: small_metrics three-pairs.txt        (exact integers, about 1.1 GB of memory, two minutes)
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <map>
#include <set>
#include <string>
#include <thread>
#include <vector>
using std::array; using std::vector;
typedef uint64_t Word;                       // 15 leg counts, 4 bits each, pair p in bits 4p..4p+3
static int pr[6][6];
static void need(bool ok, const char* what) { if (!ok) { printf("FAIL: %s\n", what); exit(1); } }

// ---------------------------------------------------------------- schedules
struct Slot { array<int, 6> venue, rival; };
static vector<Slot> slots;
static void matchings(Slot s, unsigned free) {
  if (!free) { slots.push_back(s); return; }
  int a = __builtin_ctz(free);
  for (int b = a + 1; b < 6; b++) if (free >> b & 1) {
    s.rival[a] = b; s.rival[b] = a;
    for (int host : {a, b}) { s.venue[a] = s.venue[b] = host; matchings(s, free & ~(1u << a) & ~(1u << b)); }
  }
}
struct State {
  bool visited[6][6] = {};                   // visited[i][h]: team i has played at h
  int streak[6] = {}, at[6] = {0, 1, 2, 3, 4, 5}, last[6] = {-1, -1, -1, -1, -1, -1};
  int legs[15] = {}, day = 0;
  // plays one more day. false if a rule is broken
  bool play(const Slot& s) {
    for (int i = 0; i < 6; i++) {
      int h = s.venue[i];
      if (s.rival[i] == last[i]) return false;
      if (h != i) { if (visited[i][h]) return false; visited[i][h] = true; }
      streak[i] = h == i ? std::max(streak[i], 0) + 1 : std::min(streak[i], 0) - 1;
      if (abs(streak[i]) > 3) return false;
      if (at[i] != h) legs[pr[at[i]][h]]++;
      at[i] = h; last[i] = s.rival[i];
    }
    day++;
    return true;
  }
  Word finish() const {                      // everybody goes home
    int l[15]; std::copy(legs, legs + 15, l);
    for (int i = 0; i < 6; i++) if (at[i] != i) l[pr[at[i]][i]]++;
    Word w = 0;
    for (int p = 0; p < 15; p++) { need(l[p] < 16, "leg count"); w |= Word(l[p]) << 4 * p; }
    return w;
  }
};
static void extend(const State& s, vector<Word>& out) {
  if (s.day == 10) { out.push_back(s.finish()); return; }
  for (auto& x : slots) { State t = s; if (t.play(x)) extend(t, out); }
}
static int legs(Word w, int p) { return w >> 4 * p & 15; }

// ---------------------------------------------------------------- line orders
typedef array<int, 5> Cut;                   // legs over each of the five gaps
static vector<array<int, 6>> orders;
static Cut cutOf(const int* side, const array<int, 6>& o) {
  Cut c; int m = 0;
  for (int k = 0; k < 5; k++) { m |= 1 << o[k]; c[k] = side[m]; }
  return c;
}
static void sides(Word w, int* side) {
  for (int m = 0; m < 64; m++) { side[m] = 0;
    for (int i = 0; i < 6; i++) for (int j = i + 1; j < 6; j++)
      if ((m >> i & 1) != (m >> j & 1)) side[m] += legs(w, pr[i][j]); }
}
static size_t slot5(const Cut& c) { size_t z = 0; for (int x : c) { need(x < 64, "cut"); z = z << 6 | x; } return z; }

template <class F> static void parallel(size_t n, F f) {
  vector<std::thread> t; const int T = 4;
  for (int k = 0; k < T; k++) t.emplace_back([=] { f(k, n * k / T, n * (k + 1) / T); });
  for (auto& x : t) x.join();
}

// least length + (legs on the pairs in m) over the given words, for all m at once
static vector<uint8_t> leastByMask(const vector<Word>& ws) {
  vector<vector<uint8_t>> part(4, vector<uint8_t>(1 << 15, 255));
  parallel(ws.size(), [&](int k, size_t a, size_t b) {
    vector<uint8_t> cost(1 << 15); uint8_t* c = cost.data(); uint8_t* best = part[k].data();
    for (size_t i = a; i < b; i++) {
      int len = 0; for (int p = 0; p < 15; p++) len += legs(ws[i], p);
      c[0] = len;                            // at most 60 legs, so at most 120
      for (int p = 0; p < 15; p++) { uint8_t x = legs(ws[i], p); int n = 1 << p; for (int m = 0; m < n; m++) c[n + m] = c[m] + x; }
      for (int m = 0; m < 1 << 15; m++) best[m] = c[m] < best[m] ? c[m] : best[m];
    }
  });
  for (int k = 1; k < 4; k++) for (int m = 0; m < 1 << 15; m++) part[0][m] = std::min(part[0][m], part[k][m]);
  return part[0];
}
static int moved(int m, const array<int, 6>& o) {
  int z = 0;
  for (int i = 0; i < 6; i++) for (int j = i + 1; j < 6; j++) if (m >> pr[i][j] & 1) z |= 1 << pr[o[i]][o[j]];
  return z;
}

int main(int argc, char** argv) {
  need(argc == 2, "usage: small_metrics three-pairs.txt");
  int n = 0; for (int i = 0; i < 6; i++) for (int j = i + 1; j < 6; j++) pr[i][j] = pr[j][i] = n++;
  matchings(Slot(), 63); need(slots.size() == 120, "120 days");
  array<int, 6> o = {0, 1, 2, 3, 4, 5};
  do orders.push_back(o); while (std::next_permutation(o.begin(), o.end()));

  // 1. every schedule with the first day fixed
  State first; need(first.play(slots[0]), "first day");
  vector<vector<Word>> bag(120);
  { vector<std::thread> t;
    for (int k = 0; k < 4; k++) t.emplace_back([&, k] {
      for (int j = k; j < 120; j += 4) { State s = first; if (s.play(slots[j])) extend(s, bag[j]); } });
    for (auto& x : t) x.join(); }
  vector<Word> all; size_t total = 0; for (auto& b : bag) total += b.size();
  all.reserve(total);
  for (auto& b : bag) { all.insert(all.end(), b.begin(), b.end()); vector<Word>().swap(b); }
  std::sort(all.begin(), all.end()); all.erase(std::unique(all.begin(), all.end()), all.end());
  printf("schedules with the first day fixed: %zu, different leg counts: %zu\n", total, all.size());
  need(total == 54427728, "count of Loyen, Bart, Richoux and van den Berg");

  // 2. cut counts in all orders. Undominated ones, each shown optimal at positive gaps
  vector<vector<bool>> seen(4, vector<bool>(1u << 30));
  parallel(all.size(), [&](int k, size_t a, size_t b) { int side[64];
    for (size_t i = a; i < b; i++) { sides(all[i], side); for (auto& q : orders) seen[k][slot5(cutOf(side, q))] = true; } });
  vector<Cut> cuts;
  for (size_t z = 0; z < 1u << 30; z++) if (seen[0][z] || seen[1][z] || seen[2][z] || seen[3][z])
    cuts.push_back({int(z >> 24), int(z >> 18 & 63), int(z >> 12 & 63), int(z >> 6 & 63), int(z & 63)});
  vector<vector<bool>>().swap(seen);
  std::set<Cut> lineOpt;
  for (auto& c : cuts) {
    bool beaten = false;
    for (auto& d : cuts) if (d != c) { bool le = true; for (int k = 0; k < 5; k++) le &= d[k] <= c[k]; beaten |= le; }
    if (!beaten) lineOpt.insert(c);
  }
  printf("cut counts: %zu, undominated: %zu\n", cuts.size(), lineOpt.size());
  auto price = [](const Cut& c, const Cut& g) { int s = 0; for (int k = 0; k < 5; k++) s += c[k] * g[k]; return s; };
  for (auto& c : lineOpt) {
    bool ok = false;
    for (Cut g : {Cut{1, 1, 1, 1, 1}, Cut{3, 3, 3, 1, 3}, Cut{3, 1, 3, 3, 3}}) {
      int least = 1 << 30; for (auto& d : cuts) least = std::min(least, price(d, g));
      ok |= price(c, g) == least; }
    need(ok, "an undominated cut count is not optimal at the listed gaps");
    printf("  %d %d %d %d %d\n", c[0], c[1], c[2], c[3], c[4]);
  }
  need(lineOpt.size() == 7, "seven line profiles");

  // 3. the library, then all metrics with distances 1 and 2
  vector<Word> lib;
  { vector<vector<Word>> part(4);
    parallel(all.size(), [&](int k, size_t a, size_t b) { int side[64];
      for (size_t i = a; i < b; i++) { sides(all[i], side);
        for (auto& q : orders) if (lineOpt.count(cutOf(side, q))) { part[k].push_back(all[i]); break; } } });
    for (auto& p : part) lib.insert(lib.end(), p.begin(), p.end()); }
  auto X = leastByMask(all), L = leastByMask(lib);
  auto both = [&](int m) { int x = 255, l = 255; for (auto& q : orders) { int z = moved(m, q); x = std::min<int>(x, X[z]); l = std::min<int>(l, L[z]); } return std::make_pair(x, l); };
  auto pairs = [&](std::initializer_list<array<int, 2>> e) { int m = 0; for (auto& x : e) m |= 1 << pr[x[0]][x[1]]; return m; };
  auto paper = both(pairs({{0, 1}, {4, 5}})), three = both(pairs({{0, 1}, {2, 3}, {4, 5}}));
  printf("two pairs at distance 2 (2012 paper): best %d, best line-optimal %d\n", paper.first, paper.second);
  printf("three pairs at distance 2:            best %d, best line-optimal %d\n", three.first, three.second);
  need(paper == std::make_pair(43, 44) && three == std::make_pair(44, 46), "values");
  std::map<int, std::pair<int, int>> kinds;
  for (int m = 0; m < 1 << 15; m++) { int c = m; for (auto& q : orders) c = std::min(c, moved(m, q)); if (c == m) kinds[m] = both(m); }
  std::pair<int, int> top = {1, 1}; int attained = 0;
  for (auto& [m, v] : kinds) if (long(v.second) * top.first > long(top.second) * v.first) top = v;
  for (auto& [m, v] : kinds) attained += long(v.second) * top.first == long(top.second) * v.first;
  printf("metrics with distances 1 and 2, up to relabeling: %zu. Largest ratio %d/%d, reached by %d\n", kinds.size(), top.second, top.first, attained);
  need(kinds.size() == 156 && top == three, "largest among distances 1 and 2");

  // 4a. the printed schedule
  { std::ifstream f(argv[1]); array<std::string, 6> t; for (auto& s : t) need(bool(f >> s) && s.size() == 10, "schedule file");
    State s;
    for (int d = 0; d < 10; d++) { bool ok = false;
      for (auto& x : slots) { bool same = true; for (int i = 0; i < 6; i++) same &= t[i][d] == '0' + x.venue[i]; if (same) ok = s.play(x); }
      need(ok, "schedule breaks a rule"); }
    Word w = s.finish(); int c = 0; for (int p = 0; p < 15; p++) c += legs(w, p); int len = c;
    for (auto e : {array<int, 2>{0, 1}, {2, 3}, {4, 5}}) c += legs(w, pr[e[0]][e[1]]);
    printf("three-pairs.txt: legal, %d legs, travel %d\n", len, c); need(c == 44, "travel 44"); }

  // 4b. one fixed order, as in Section 6. All gaps are 1 in the order 1 3 2 5 4 6 of the paper's teams
  auto dist = [](int i, int j) { return i == j ? 0 : (std::min(i, j) == 0 && std::max(i, j) == 1) || (std::min(i, j) == 4 && std::max(i, j) == 5) ? 2 : 1; };
  auto section6 = [&](array<int, 6> line) {
    Cut g; for (int k = 0; k < 5; k++) g[k] = dist(line[k], line[k + 1]);
    int least = 1 << 30, best = 1 << 30; for (auto& c : lineOpt) least = std::min(least, price(c, g));
    for (Word w : lib) { int side[64]; sides(w, side);
      for (auto& q : orders) { Cut c = cutOf(side, q); if (price(c, g) != least || !lineOpt.count(c)) continue;
        int t = 0; for (int i = 0; i < 6; i++) for (int j = i + 1; j < 6; j++) t += legs(w, pr[q[i]][q[j]]) * dist(line[i], line[j]);
        best = std::min(best, t); } }
    return best; };
  int a = section6({0, 2, 1, 4, 3, 5}), b = section6({0, 1, 2, 3, 4, 5});
  printf("Section 6 procedure on the 2012 example: order 1 3 2 5 4 6 gives %d, order 1 2 3 4 5 6 gives %d\n", a, b);
  need(a == 46 && b == 53, "Section 6 values");
  puts("ALL SMALL-METRIC CHECKS PASSED");
}
