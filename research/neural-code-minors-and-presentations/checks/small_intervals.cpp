// All neural codes of rank at most R (dissertation conventions), all intervals between them,
// and a test of each interval for unimodality. Written for the second check of extensions.md.
//
// A code is stored as a pair (M, W). M is the finite meet-semilattice formed by the empty set and
// the nonempty proper trunks, ordered by inclusion. W is the set of least trunks of the nonempty
// words. Every nonempty word has a least trunk, and different words have different ones.
// A pair (M, W) is a code exactly when different elements of M lie above different subsets of W.
// The minors of (M, W) are the subsets S of M that contain 0 and are closed under meets. Each word
// w moves to the least member of S above it, and to the empty word if there is none.
// See extensions.md, "How minors are listed". No covering theorem is used.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
typedef vector<int> V;

struct Code {            // element 0 is the least element
  int n; int up[12];     // up[x] = bitmask of the elements >= x
  int w;                 // bitmask of the words, never containing 0
};
static bool leq(const Code& c, int x, int y) { return c.up[x] >> y & 1; }

// ---- canonical form: colour refinement, then branching on the first cell that is not a point ----
static void refine(const Code& c, V& col) {
  int n = c.n, k = 0;
  for (;;) {
    vector<V> key(n);
    for (int x = 0; x < n; x++) {
      V a, b;
      for (int y = 0; y < n; y++) if (y != x) { if (leq(c, x, y)) a.push_back(col[y]); if (leq(c, y, x)) b.push_back(col[y]); }
      sort(a.begin(), a.end()); sort(b.begin(), b.end());
      key[x] = {col[x], (int)a.size()};
      key[x].insert(key[x].end(), a.begin(), a.end());
      key[x].insert(key[x].end(), b.begin(), b.end());
    }
    vector<V> s = key; sort(s.begin(), s.end()); s.erase(unique(s.begin(), s.end()), s.end());
    for (int x = 0; x < n; x++) col[x] = lower_bound(s.begin(), s.end(), key[x]) - s.begin();
    if ((int)s.size() == k) return;
    k = s.size();
  }
}
static bool twins(const Code& c, int x, int y) {   // swapping x and y is an automorphism
  if ((c.w >> x & 1) != (c.w >> y & 1) || leq(c, x, y) || leq(c, y, x)) return false;
  int m = ~(1 << x | 1 << y);
  if ((c.up[x] & m) != (c.up[y] & m)) return false;
  for (int z = 0; z < c.n; z++) if (z != x && z != y && leq(c, z, x) != leq(c, z, y)) return false;
  return true;
}
static void leaves(const Code& c, V col, string& best) {
  refine(c, col);
  int n = c.n, cell = -1;
  vector<V> cls(n);
  for (int x = 0; x < n; x++) cls[col[x]].push_back(x);
  for (int k = 0; k < n && cell < 0; k++) if (cls[k].size() > 1) cell = k;
  if (cell < 0) {
    V at(n); for (int x = 0; x < n; x++) at[col[x]] = x;
    string s; s += (char)n;
    for (int i = 0; i < n; i++) {
      int r = 0; for (int j = 0; j < n; j++) if (leq(c, at[i], at[j])) r |= 1 << j;
      s += (char)(r & 255); s += (char)(r >> 8); s += (char)(c.w >> at[i] & 1);
    }
    if (best.empty() || s < best) best = s;
    return;
  }
  bool tw = true;
  for (int x : cls[cell]) if (x != cls[cell][0] && !twins(c, x, cls[cell][0])) tw = false;
  for (int x : cls[cell]) {
    V d(n); for (int y = 0; y < n; y++) d[y] = 2 * col[y] + (col[y] == cell && y != x);
    leaves(c, d, best);
    if (tw) break;
  }
}
static string canon(const Code& c) {
  static unordered_map<string, string> memo;
  string raw; raw += (char)c.n; raw.append((const char*)c.up, 4 * c.n); raw.append((const char*)&c.w, 4);
  auto it = memo.find(raw); if (it != memo.end()) return it->second;
  V col(c.n); for (int x = 0; x < c.n; x++) col[x] = c.w >> x & 1;
  string b; leaves(c, col, b);
  if (memo.size() < 6000000) memo[raw] = b;
  return b;
}

// ---- meets ----
static int meet(const Code& c, int x, int y) {
  int best = 0, lb = -1;
  for (int z = 0; z < c.n; z++) if (leq(c, z, x) && leq(c, z, y)) { int k = __builtin_popcount(c.up[z]); if (lb < 0 || k < lb) lb = k, best = z; }
  return best;             // the lower bound with the fewest elements above it is the greatest one
}
static bool is_code(const Code& c) {
  set<int> seen;
  for (int t = 0; t < c.n; t++) {
    int s = 0; for (int x = 1; x < c.n; x++) if ((c.w >> x & 1) && leq(c, x, t)) s |= 1 << x;
    if (!seen.insert(s).second) return false;
  }
  return true;
}
static bool unimodal(const V& a) {
  size_t i = 0;
  while (i + 1 < a.size() && a[i] <= a[i + 1]) i++;
  while (i + 1 < a.size() && a[i] >= a[i + 1]) i++;
  return i + 1 == a.size();
}
static string show(const Code& c) {      // neurons = trunks, numbered from 1
  string s = "{0";
  for (int x = 1; x < c.n; x++) if (c.w >> x & 1) { s += ", "; for (int t = 1; t < c.n; t++) if (leq(c, x, t)) s += char('0' + t); }
  return s + "}";
}

int main(int argc, char** argv) {
  int R = argc > 1 ? atoi(argv[1]) : 7;
  // Grow semilattices from below: insert a new atom under an up-set U such that two members of U
  // with a nonzero meet have their meet in U. Removing any atom reverses this step.
  Code one; one.n = 1; one.up[0] = 1; one.w = 0;
  vector<vector<Code>> semi(R + 1), lev(R + 1);
  semi[0] = {one};
  for (int r = 1; r <= R; r++) {
    set<string> seen;
    for (const Code& c : semi[r - 1]) for (int U = 0; U < 1 << c.n; U += 2) {
      bool ok = true;
      for (int x = 1; x < c.n && ok; x++) if (U >> x & 1) {
        if (c.up[x] & ~U) ok = false;
        for (int y = 1; y < x && ok; y++) if (U >> y & 1) { int m = meet(c, x, y); if (m && !(U >> m & 1)) ok = false; }
      }
      if (!ok) continue;
      Code d = c; d.up[d.n] = U | 1 << d.n; d.up[0] |= 1 << d.n; d.n++;
      if (seen.insert(canon(d)).second) semi[r].push_back(d);
    }
  }
  map<string, int> id; vector<int> off(R + 2, 0); vector<Code> all;
  for (int r = 0; r <= R; r++) {
    off[r] = all.size();
    for (const Code& c : semi[r]) for (int W = 0; W < 1 << c.n; W += 2) {
      Code d = c; d.w = W;
      if (is_code(d) && id.emplace(canon(d), (int)all.size()).second) all.push_back(d);
    }
    printf("rank %d: %zu semilattices, %zu codes\n", r, semi[r].size(), all.size() - off[r]);
  }
  off[R + 1] = all.size();
  int N = all.size(), B = N / 64 + 1;
  vector<vector<uint64_t>> down(N, vector<uint64_t>(B)), up = down;
  for (int i = 0; i < N; i++) {
    const Code& c = all[i];
    for (int S = 1; S < 1 << c.n; S += 2) {
      V e; for (int x = 0; x < c.n; x++) if (S >> x & 1) e.push_back(x);
      bool ok = true;
      for (size_t a = 0; a < e.size() && ok; a++) for (size_t b = 0; b < a && ok; b++) ok = S >> meet(c, e[a], e[b]) & 1;
      if (!ok) continue;
      Code d; d.n = e.size(); d.w = 0;
      for (int a = 0; a < d.n; a++) { d.up[a] = 0; for (int b = 0; b < d.n; b++) if (leq(c, e[a], e[b])) d.up[a] |= 1 << b; }
      for (int x = 1; x < c.n; x++) if (c.w >> x & 1) {
        int best = 0;                                   // least member of S above x
        for (int a = 1; a < d.n; a++) if (leq(c, x, e[a]) && (!best || leq(c, e[a], e[best]))) best = a;
        if (best) d.w |= 1 << best;
      }
      auto it = id.find(canon(d));
      if (it == id.end()) { puts("FAIL: a minor is missing from the list"); return 1; }
      down[i][it->second / 64] |= 1ull << it->second % 64;
      up[it->second][i / 64] |= 1ull << i % 64;
    }
  }
  long total = 0; vector<long> bad(R + 1);
  map<string, int> kinds; set<int> tops; map<int, int> topwords;
  for (int z = 0; z < N; z++) {
    int rz = all[z].n - 1;
    for (int a = 0; a < N; a++) if (down[z][a / 64] >> a % 64 & 1) {
      // the relation must be transitive
      for (int k = 0; k < B; k++) if (down[a][k] & ~down[z][k]) { puts("FAIL: not transitive"); return 1; }
      total++;
      V cnt(R + 1);
      for (int k = 0; k < B; k++) for (uint64_t m = down[z][k] & up[a][k]; m; m &= m - 1) cnt[all[64 * k + __builtin_ctzll(m)].n - 1]++;
      int ra = all[a].n - 1; V cut(cnt.begin() + ra, cnt.begin() + rz + 1);
      if (unimodal(cut)) continue;
      bad[rz]++; topwords[__builtin_popcount(all[z].w) + 1]++;
      if (ra < 4) tops.insert(z);
      string s = "bottom rank " + to_string(ra) + ", " + to_string(__builtin_popcount(all[a].w) + 1) + " words, counts";
      for (int q : cut) s += " " + to_string(q);
      kinds[s]++;
      if (argc > 2) printf("  %s <= %s:%s\n", show(all[a]).c_str(), show(all[z]).c_str(), s.c_str());
    }
  }
  printf("intervals: %ld\n", total);
  for (int r = 0; r <= R; r++) printf("top rank %d: %ld not unimodal\n", r, bad[r]);
  for (auto& k : kinds) printf("  %d x %s\n", k.second, k.first.c_str());
  for (auto& k : topwords) printf("  top with %d words: %d\n", k.first, k.second);
  if (!tops.empty()) printf("  different tops of those with bottom rank below 4: %zu\n", tops.size());
}
