// Second program: the least number of colours for every abstract order type with 4 to N points (N <= 9).
// A set is built from a smaller one by adding an extreme point e. Seen from e, the other points have a
// left-to-right order. In this order the signs of the four triples of any four points,
// (abc, abd, acd, bcd), change at most once. Every order that satisfies this is tried.
// Types are compared by their lambda-matrices (number of points to the left of each directed line).
// Whether k colours are enough is decided by a plain backtracking search.
// "ordertypes N" runs over all types with up to N points. "ordertypes points FILE" reads one set of points.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
typedef unsigned long long u64;

struct Type { int n; signed char x[12][12][12]; };           // x[a][b][c] = +1 if a, b, c turn left

static void put(Type &t, int a, int b, int c, int s) {
  t.x[a][b][c] = t.x[b][c][a] = t.x[c][a][b] = s;
  t.x[b][a][c] = t.x[a][c][b] = t.x[c][b][a] = -s;
}

// canonical name: smallest lambda-matrix over all extreme points, both orientations
static string name(const Type &t) {
  int n = t.n; string best;
  int left[12][12] = {};
  for (int a = 0; a < n; a++) for (int b = 0; b < n; b++) if (a != b)
    for (int c = 0; c < n; c++) if (c != a && c != b && t.x[a][b][c] > 0) left[a][b]++;
  for (int mirror = 0; mirror < 2; mirror++) for (int e = 0; e < n; e++) {
    auto L = [&](int a, int b) { return mirror ? n - 2 - left[a][b] : left[a][b]; };
    int order[12]; order[0] = e; bool used[12] = {}; bool extreme = true;
    for (int b = 0; b < n && extreme; b++) if (b != e) {      // place of b in the view from e
      int place = n - 1 - L(e, b);                           // the first one has all others on its left
      if (used[place]) extreme = false; else { used[place] = true; order[place] = b; }
    }
    if (!extreme) continue;
    string s;
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) s += char('0' + L(order[i], order[j]));
    if (best.empty() || s < best) best = s;
  }
  return best;
}

static bool insideTriangle(const Type &t, int p, int a, int b, int c) {
  return t.x[a][b][p] == t.x[b][c][p] && t.x[b][c][p] == t.x[c][a][p];
}

static int largestConvex(const Type &t) {                    // no point inside a triangle of three others
  int n = t.n, best = 3;
  vector<unsigned> bad;
  for (int p = 0; p < n; p++) for (int a = 0; a < n; a++) for (int b = a + 1; b < n; b++) for (int c = b + 1; c < n; c++)
    if (p != a && p != b && p != c && insideTriangle(t, p, a, b, c)) bad.push_back(1u << p | 1u << a | 1u << b | 1u << c);
  for (unsigned m = 0; m < 1u << n; m++) {
    int k = __builtin_popcount(m); if (k <= best) continue;
    bool ok = true; for (unsigned q : bad) if ((q & m) == q) { ok = false; break; }
    if (ok) best = k;
  }
  return best;
}

static int S;                                                // number of segments
static u64 apart[70];                                        // segments that do not meet segment v

static void segments(const Type &t) {
  vector<pair<int, int>> e;
  for (int a = 0; a < t.n; a++) for (int b = a + 1; b < t.n; b++) e.push_back({a, b});
  S = e.size();
  for (int i = 0; i < S; i++) { apart[i] = 0; for (int j = 0; j < S; j++) if (i != j) {
    int a = e[i].first, b = e[i].second, c = e[j].first, d = e[j].second;
    if (a == c || a == d || b == c || b == d) continue;
    bool cross = t.x[a][b][c] != t.x[a][b][d] && t.x[c][d][a] != t.x[c][d][b];
    if (!cross) apart[i] |= 1ull << j;
  } }
}
// allowed[c] = uncoloured segments that may still get colour c. The first "used" colours are in use.
static bool search(u64 left, vector<u64> &allowed, int used, int k) {
  if (!left) return true;
  int pick = -1, fewest = 99, most = -1;
  for (u64 r = left; r; r &= r - 1) {                        // a segment with the fewest choices
    int v = __builtin_ctzll(r), c = 0;
    for (int i = 0; i < used; i++) c += allowed[i] >> v & 1;
    c += used < k;
    int d = __builtin_popcountll(apart[v] & left);
    if (c < fewest || (c == fewest && d > most)) pick = v, fewest = c, most = d;
    if (!c) return false;
  }
  for (int i = 0; i < used + (used < k); i++) if (allowed[i] >> pick & 1) {
    u64 old = allowed[i]; allowed[i] &= ~apart[pick];
    if (search(left & ~(1ull << pick), allowed, max(used, i + 1), k)) return true;
    allowed[i] = old;
  }
  return false;
}
static bool colourable(int k) { vector<u64> a(k, ~0ull); return search((1ull << S) - 1, a, 0, k); }

static int s(int m) { int r = 0; while ((r + 1) * (r + 2) / 2 <= m) r++; return r; }

static int colours(const Type &t, int rule) {                // exact value, starting from the rule
  segments(t); int k = rule;
  while (!colourable(k)) k++;
  while (k > 1 && colourable(k - 1)) k--;
  return k;
}

static map<string, Type> next_;
static void extend(const Type &t, int *order, int len, unsigned used) {
  int n = t.n;
  if (len == n) {
    Type u; memset(&u, 0, sizeof u); u.n = n + 1;            // new point 0, then the others in this order
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
      put(u, 0, i + 1, j + 1, 1);
      for (int k = j + 1; k < n; k++) put(u, i + 1, j + 1, k + 1, t.x[order[i]][order[j]][order[k]]);
    }
    next_.insert({name(u), u});
    return;
  }
  for (int d = 0; d < n; d++) if (!(used >> d & 1)) {
    bool ok = true;
    for (int i = 0; i < len && ok; i++) for (int j = i + 1; j < len && ok; j++) for (int k = j + 1; k < len && ok; k++) {
      int a = order[i], b = order[j], c = order[k];
      int s1 = t.x[a][b][c], s2 = t.x[a][b][d], s3 = t.x[a][c][d], s4 = t.x[b][c][d];
      ok = (s1 != s2) + (s2 != s3) + (s3 != s4) <= 1;
    }
    if (ok) { order[len] = d; extend(t, order, len + 1, used | 1u << d); }
  }
}

int main(int argc, char **argv) {
  if (argc > 2) {
    FILE *f = fopen(argv[2], "r"); long long p[12][2]; Type t; memset(&t, 0, sizeof t);
    while (t.n < 11 && fscanf(f, "%lld %lld", &p[t.n][0], &p[t.n][1]) == 2) t.n++;
    for (int a = 0; a < t.n; a++) for (int b = a + 1; b < t.n; b++) for (int c = b + 1; c < t.n; c++) {
      __int128 v = (__int128)(p[b][0] - p[a][0]) * (p[c][1] - p[a][1]) - (__int128)(p[b][1] - p[a][1]) * (p[c][0] - p[a][0]);
      if (!v) { puts("three points on a line"); return 1; }
      put(t, a, b, c, v > 0 ? 1 : -1);
    }
    int m = largestConvex(t), rule = t.n - s(m), k = colours(t, rule);
    printf("%d points, largest convex subset %d, the rule gives %d, least number of colours %d\n", t.n, m, rule, k);
    return 0;
  }
  int N = argc > 1 ? atoi(argv[1]) : 8;
  if (N < 4 || N > 9) { puts("N must be from 4 to 9"); return 1; }
  vector<Type> now(1); memset(&now[0], 0, sizeof(Type)); now[0].n = 3; put(now[0], 0, 1, 2, 1);
  for (int n = 4; n <= N; n++) {
    next_.clear(); int order[12];
    for (const Type &t : now) {
      extend(t, order, 0, 0);
      Type r = t;                                            // a type and its mirror image count once
      for (auto &A : r.x) for (auto &B : A) for (auto &v : B) v = -v;
      extend(r, order, 0, 0);
    }
    now.clear(); for (auto &q : next_) now.push_back(q.second);
    map<vector<int>, long> table; long different = 0;
    for (const Type &t : now) {
      int m = largestConvex(t), rule = n - s(m), k = colours(t, rule);
      different += k != rule; table[{m, rule, k}]++;
    }
    printf("%d points: %zu order types, rule wrong for %ld\n", n, now.size(), different);
    for (auto &r : table) printf("  largest convex subset %d, rule %d, least number of colours %d: %ld types\n", r.first[0], r.first[1], r.first[2], r.second);
    fflush(stdout);
  }
}
