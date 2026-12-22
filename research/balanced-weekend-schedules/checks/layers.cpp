// Is there a schedule for n teams with total deviation at most `budget`?
//   ./layers n budget [lookahead 0/1] [reversal 0/1] [threads]     search (n = 4, 6, 8 or 10)
//   ./layers follow file ...                                       self-test on given schedules, see below
//
// Written from the definition of the problem, without using audit-opus/exhaust.cpp. The rule against immediate rematches is
// DROPPED, so an answer "none" also holds with the rule, and "found" does not by itself give a valid schedule.
//
// Method: breadth-first search over prefixes, with isomorphic prefixes merged.
//   A = pairs that met in local slots 1..t of the first half, B = the same for the second half.
//   A pair with local slots a and b is in exactly one of A, B for |a-b| values of t, so D = sum over t of |A xor B|.
//   s(i,j) = +1 if i is at home in the first meeting. The second meeting has the venues reversed, so in terms of s
//   each half is a list of signed matchings. In the second half we record the negated venue sign.
//   side(i) = venue sign of i in the last slot m of the first half. Teams 0..q-1 have side +1.
//   Weekends: slots (1,2),(3,4),...,(m-2,m-1) of half one, (m of half one, 1 of half two), (2,3),...,(m-1,m) of half two.
//   Signs over a weekend cancel. With negated signs in half two, the middle weekend says: sign in slot 1 = side.
//   Everything about the past that matters is (A, B, s on their union, side).
// Merging uses relabellings that keep the sides, and the exchange of the sides together with all venues.
//
// Lookahead (proved in extension.md): same-side games still to be played in half one cost at least half their number
// at later odd t, those of half two at later even t, and each |A xor B| is even.
//
// Reversal: playing the season backwards exchanges the halves and turns the cut after t into the cut after m-t. So
// some optimal schedule has at most half of its total in the first (m-1)/2 cuts, and larger prefixes may be dropped.
//
// Self-test: a schedule with total D is followed slot by slot. At every step its next prefix must be among the
// prefixes that the search generates with budget D, before and after a random relabelling, with the same code.
#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <thread>
#include <fstream>
#include <random>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
typedef unsigned __int128 Key;
static int n, q, m, budget; static bool look, back;

// e[i][j]: bit0 pair in A, bit1 pair in B, bit2 set if s(i,j)=+1 (only when bits 0-1 are not both 0)
struct State { uint8_t e[10][10]; };
struct __attribute__((packed)) Rec { Key k; uint8_t cost; };
static bool operator<(const Rec& a, const Rec& b) { Key x = a.k, y = b.k; return x != y ? x < y : a.cost < b.cost; }
static bool same(const Rec& a, const Rec& b) { Key x = a.k, y = b.k; return x == y; }
struct Hash { size_t operator()(Key k) const { uint64_t a = (uint64_t)k, b = (uint64_t)(k >> 64);
  a ^= b * 0x9E3779B97F4A7C15ull; a ^= a >> 31; a *= 0xBF58476D1CE4E5B9ull; a ^= a >> 29; a *= 0x94D049BB133111EBull; return a ^ (a >> 32); } };

static Key encode(const State& S, const int* p) { // p[new]=old
  Key k = 0;
  for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) { int v = S.e[p[i]][p[j]]; k = k * 7 + ((v & 3) ? (v & 3) + ((v & 4) ? 3 : 0) : 0); }
  return k; }
static State decode(Key k) {
  State S; memset(&S, 0, sizeof S);
  for (int i = n - 1; i >= 0; i--) for (int j = n - 1; j > i; j--) { int d = (int)(k % 7); k /= 7;
    if (d) { int plus = d > 3, w = plus ? d - 3 : d; S.e[i][j] = w | (plus ? 4 : 0); S.e[j][i] = w | (plus ? 0 : 4); } }
  return S; }

// Colour refinement, then try every vertex of the first cell with more than one vertex. The least code wins.
static void refine(const State& S, uint64_t* c) {
  int classes = 0;
  for (int round = 0; round < n; round++) {
    uint64_t d[10];
    for (int i = 0; i < n; i++) { uint64_t h = 0; for (int j = 0; j < n; j++) if (j != i) { uint64_t x = (c[j] * 8 + S.e[i][j] + 1) * 0x9E3779B97F4A7C15ull; x ^= x >> 29; x *= 0xBF58476D1CE4E5B9ull; x ^= x >> 32; h += x; }
      d[i] = h * 31 + c[i]; }
    // replace by ranks, keeping the old order first
    int o[10]; for (int i = 0; i < n; i++) o[i] = i;
    sort(o, o + n, [&](int a, int b) { return c[a] != c[b] ? c[a] < c[b] : d[a] < d[b]; });
    uint64_t r[10]; int k = 0;
    for (int i = 0; i < n; i++) { if (i && (c[o[i]] != c[o[i-1]] || d[o[i]] != d[o[i-1]])) k = i; r[o[i]] = k; }
    int cl = 0; for (int i = 0; i < n; i++) if (!i || r[o[i]] != r[o[i-1]]) cl++;
    memcpy(c, r, sizeof r); if (cl == classes) break; classes = cl; } }
static void search(const State& S, uint64_t* c, Key& best) {
  refine(S, c);
  int cnt[10] = {0}, p[10]; for (int i = 0; i < n; i++) cnt[c[i]]++;
  int cell = -1; for (int k = 0; k < n; k++) if (cnt[k] > 1) { cell = k; break; }
  if (cell < 0) { for (int i = 0; i < n; i++) p[c[i]] = i; best = min(best, encode(S, p)); return; }
  for (int i = 0; i < n; i++) if ((int)c[i] == cell) { uint64_t d[10]; for (int j = 0; j < n; j++) d[j] = c[j] + ((int)c[j] == cell && j != i); search(S, d, best); } }
static Key canon(const State& S) {
  Key best = ~(Key)0; uint64_t c[10];
  for (int i = 0; i < n; i++) c[i] = i < q ? 0 : q;
  search(S, c, best);
  State R; // exchange the sides and all venues
  for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) { int v = S.e[(i + q) % n][(j + q) % n]; R.e[i][j] = (v & 3) ? v ^ 4 : v; }
  for (int i = 0; i < n; i++) c[i] = i < q ? 0 : q;
  search(R, c, best);
  return best; }

static int evenUp(int x) { return (x + 1) / 2 * 2; }
static int side(int i) { return i < q ? 1 : -1; }
static int signSum(const State& S, int i, int bit) { int x = 0; for (int j = 0; j < n; j++) if (S.e[i][j] & bit) x += (S.e[i][j] & 4) ? 1 : -1; return x; }

static int lookaheadBound(const State& S, int t) {
  if (!look || t == m) return 0;
  int left1 = 0, left2 = 0, minus = 0;
  for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) if ((i < q) == (j < q)) { left1 += !(S.e[i][j] & 1); left2 += !(S.e[i][j] & 2); }
  // One weekend is half finished: of half one if t is odd, of half two if t is even. Its second slot has at most
  // `minus` same-side games, where `minus` counts the teams off the alternating pattern now.
  for (int i = 0; i < n; i++) if (t & 1) minus += signSum(S, i, 1) != side(i); else minus += signSum(S, i, 2) != 0;
  if (t & 1) left1 = max(0, left1 - minus); else left2 = max(0, left2 - minus);
  return evenUp((left1 + 1) / 2) + evenUp((left2 + 1) / 2); }

struct Step {
  State S; int bit, sgn[10], limit; vector<State>* out;
  // Adds a perfect matching to half `bit`. sgn = prescribed signs (0 = free). `fresh` counts games not yet in the other half.
  void go(int used, int fresh) {
    if (fresh > limit) return;
    int i = 0; while (i < n && (used >> i & 1)) i++;
    if (i == n) { out->push_back(S); return; }
    for (int j = i + 1; j < n; j++) if (!(used >> j & 1)) {
      int v = S.e[i][j]; if (v & bit) continue;
      for (int plus = 0; plus < 2; plus++) {
        if (sgn[i] && (sgn[i] > 0) != (plus == 1)) continue;
        if (sgn[j] && (sgn[j] > 0) != (plus == 0)) continue;
        if (v && ((v & 4) != 0) != (plus == 1)) continue;
        int a = S.e[i][j], b = S.e[j][i];
        S.e[i][j] = (v & 3) | bit | (plus ? 4 : 0); S.e[j][i] = (v & 3) | bit | (plus ? 0 : 4);
        go(used | 1 << i | 1 << j, fresh + !v);
        S.e[i][j] = a; S.e[j][i] = b; } } } };

static int diff(const State& S) { int x = 0; for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) { int v = S.e[i][j] & 3; x += v == 1 || v == 2; } return x; }

// All successors of a prefix of length t with cost so far `cost`.
template <class F> static void expand(const State& S, int t, int cost, F&& emit) {
  int u = t + 1, room = budget - cost; // |A xor B| at time u may be at most room
  if (back && t == (m - 1) / 2 && 2 * cost > budget) return;
  vector<State> mid, fin; Step a; a.S = S; a.out = &mid; a.limit = 99;
  int forced = (u % 2 == 0 || u == m) ? 1 : 2;    // the half whose signs are prescribed in slot u
  a.bit = forced;
  for (int i = 0; i < n; i++) {
    if (u == m || u == 1) a.sgn[i] = side(i);                                    // slot m of half one, slot 1 of half two
    else if (forced == 1) a.sgn[i] = -signSum(S, i, 1);                          // u even: sum over odd prefix is the last sign
    else a.sgn[i] = -(signSum(S, i, 2) - side(i)); }                             // u odd: prefix sum is side + last sign
  a.go(0, 0);
  for (auto& M : mid) {
    // Both halves then have |A|=|B|, so |A xor B| is twice the number of pairs only in the free half.
    // The part of the lookahead bound that belongs to the prescribed half is known already.
    int other = 3 - forced, only = 0, left = 0;
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) { only += (M.e[i][j] & 3) == other; left += (i < q) == (j < q) && !(M.e[i][j] & forced); }
    Step b; b.S = M; b.out = &fin; b.bit = other; b.limit = (room - (look ? evenUp((left + 1) / 2) : 0)) / 2 - only; fin.clear();
    for (int i = 0; i < n; i++) b.sgn[i] = u == m ? -(signSum(M, i, 2) - side(i)) : 0;   // at u = m half two is prescribed too
    if (b.limit < 0) continue;
    b.go(0, 0);
    for (auto& T : fin) { int c = u == m ? 0 : diff(T); if (u == m && diff(T)) continue;
      if (cost + c + lookaheadBound(T, u) <= budget) emit(T, cost + c); } } }

static void setSize(int teams) { n = teams; q = n / 2; m = n - 1; }

static bool follow(const char* name) {
  ifstream in(name); string line; vector<vector<int>> R;
  while (getline(in, line)) { istringstream w(line); vector<int> r; int v; while (w >> v) r.push_back(v); if (r.size()) R.push_back(r); }
  if (R.size() < 4 || R.size() > 10 || R.size() % 2) { printf("%s: 4, 6, 8 or 10 teams needed\n", name); return false; }
  setSize(R.size()); look = true; mt19937 rng(1);
  vector<int> name1, name2; for (int i = 0; i < n; i++) (R[i][m - 1] > 0 ? name1 : name2).push_back(i);
  name1.insert(name1.end(), name2.begin(), name2.end()); vector<int> pos(n); for (int i = 0; i < n; i++) pos[name1[i]] = i;
  auto prefix = [&](int t) { State S; memset(&S, 0, sizeof S);
    for (int i = 0; i < n; i++) for (int h = 0; h < 2; h++) for (int s = 0; s < t; s++) { int v = R[i][h * m + s], j = abs(v) - 1;
      S.e[pos[i]][pos[j]] = (S.e[pos[i]][pos[j]] & 3) | (h + 1) | ((v > 0) != (h == 1) ? 4 : 0); }
    return S; };
  budget = 0; int early = 0; for (int t = 1; t < m; t++) { budget += diff(prefix(t)); if (2 * t < m) early += diff(prefix(t)); }
  back = 2 * early <= budget; // the reversal rule must not drop such a schedule either
  int cost = 0; bool good = true;
  for (int t = 0; t < m; t++) {
    State S = prefix(t), T = prefix(t + 1); int c = diff(T), hits = 0; Key want = canon(T);
    int p[10]; for (int i = 0; i < n; i++) p[i] = i; shuffle(p, p + q, rng); shuffle(p + q, p + n, rng);
    State U; for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) U.e[i][j] = T.e[p[i]][p[j]];
    good &= canon(U) == want; // the code does not depend on the labels
    for (const State& start : {S, decode(canon(S))}) { bool hit = false; expand(start, t, cost, [&](const State& X, int d) { hit |= d == cost + c && canon(X) == want; }); hits += hit; }
    good &= hits == 2; cost += c; }
  printf("%s: n=%d D=%d %s\n", name, n, budget, good ? "followed to the end" : "LOST"); return good; }

int main(int argc, char** argv) {
  if (argc > 2 && !strcmp(argv[1], "follow")) { bool ok = true; for (int i = 2; i < argc; i++) ok &= follow(argv[i]); return !ok; }
  if (argc < 3) { fprintf(stderr, "usage: layers n budget [lookahead] [reversal] [threads]\n"); return 2; }
  setSize(atoi(argv[1])); budget = atoi(argv[2]); look = argc > 3 ? atoi(argv[3]) : 1; back = argc > 4 ? atoi(argv[4]) : 1;
  int threads = argc > 5 ? atoi(argv[5]) : 1;
  if (n < 4 || n > 10 || n % 2) { fprintf(stderr, "n must be 4, 6, 8 or 10\n"); return 2; }
  const char* tag = look ? (back ? "lookahead on, reversal on" : "lookahead on, reversal off") : (back ? "lookahead off, reversal on" : "lookahead off, reversal off");
  State S0; memset(&S0, 0, sizeof S0);
  vector<Rec> layer{{canon(S0), 0}};
  for (int t = 0; t < m; t++) {
    const int SH = 256; vector<vector<Rec>> next(SH); vector<size_t> trigger(SH, 1 << 12); vector<mutex> mu(SH);
    auto merge = [](vector<Rec>& v) { sort(v.begin(), v.end()); v.erase(unique(v.begin(), v.end(), same), v.end()); };
    atomic<size_t> pos{0}; atomic<long long> made{0}; vector<thread> pool;
    for (int w = 0; w < threads; w++) pool.emplace_back([&] {
      for (;;) { size_t a = pos.fetch_add(16); if (a >= layer.size()) break;
        for (size_t i = a; i < min(a + 16, layer.size()); i++)
          expand(decode(layer[i].k), t, layer[i].cost, [&](const State& T, int c) {
            made++; Key k = canon(T); size_t h = Hash()(k) >> 56; lock_guard<mutex> g(mu[h]);
            next[h].push_back({k, (uint8_t)c});
            if (next[h].size() >= trigger[h]) { merge(next[h]); trigger[h] = max<size_t>(1 << 12, next[h].size() * 5 / 4); next[h].reserve(trigger[h]); } }); } });
    for (auto& x : pool) x.join();
    vector<Rec>().swap(layer); int lo = 999; size_t total = 0;
    for (auto& x : next) { merge(x); total += x.size(); }
    layer.reserve(total);
    for (auto& x : next) { for (auto& y : x) lo = min<int>(lo, y.cost); layer.insert(layer.end(), x.begin(), x.end()); vector<Rec>().swap(x); }
    printf("slot %d: %zu prefixes up to relabelling (%lld before merging)\n", t + 1, layer.size(), (long long)made); fflush(stdout);
    if (layer.empty()) { printf("RESULT n=%d: no schedule with D <= %d, even with immediate rematches allowed (%s)\n", n, budget, tag); return 0; }
    if (t + 1 == m) printf("RESULT n=%d: minimum %d when immediate rematches are allowed (%s)\n", n, lo, tag); } }
