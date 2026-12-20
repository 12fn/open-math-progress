// Independent audit of A371505 (n_k = # submonoids S_k <= M <= U_k).
// Mode "join K": for k <= K, derive the closure structure from set-partition
//   joins (product type of e_P e_Q = type(P v Q), validated against real diagram
//   multiplication for k <= 7 by diagrams.py), and compare it with my own
//   implementation of the order of Thm 3.4 (weak inequality).
// Mode "count K": count antichains of that order for k <= K with a
//   component-splitting, memoised independent-set counter (different
//   recurrence from the submission's downset recursion and Lean shift-mask).
#include <bits/stdc++.h>
using namespace std;
typedef vector<int> Part;
typedef unsigned __int128 u128;

void parts(int n, int mx, Part &cur, vector<Part> &out) {
  if (n == 0) { out.push_back(cur); return; }
  for (int p = min(n, mx); p >= 1; --p) { cur.push_back(p); parts(n - p, p, cur, out); cur.pop_back(); }
}
int smin(const Part &a) { int s = INT_MAX; for (int x : a) if (x > 1) s = min(s, x); return s; }
// can parts of b (items) be grouped so groups sum exactly to parts of a (bins)?
bool pack(vector<int> &items, size_t i, vector<int> &bins) {
  if (i == items.size()) { for (int r : bins) if (r) return false; return true; }
  set<int> tried;
  for (auto &r : bins) if (r >= items[i] && !tried.count(r)) {
    tried.insert(r); r -= items[i];
    bool ok = pack(items, i + 1, bins); r += items[i];
    if (ok) return true;
  }
  return false;
}
bool le(const Part &a, const Part &b) {  // a <= b : a coarser, s(a) >= s(b)
  if (smin(a) < smin(b)) return false;
  vector<int> it(b.begin(), b.end()), bi(a.begin(), a.end());
  return pack(it, 0, bi);
}
vector<Part> types(int k) {
  vector<Part> all; Part c; parts(k, k, c, all);
  vector<Part> t; for (auto &p : all) if (p[0] > 1) t.push_back(p);
  return t;
}

int joinmode(int K) {
  for (int k = 2; k <= K; ++k) {
    vector<Part> all; Part c; parts(k, k, c, all);
    map<Part, int> id; for (size_t i = 0; i < all.size(); ++i) id[all[i]] = i;
    int m = all.size();
    vector<vector<set<int>>> T(m, vector<set<int>>(m));
    // enumerate set partitions Q as restricted growth strings
    vector<int> rgs(k, 0), mx(k, 0);
    vector<vector<int>> Qs; vector<int> Qt;
    function<void(int, int)> gen = [&](int i, int top) {
      if (i == k) {
        Qs.push_back(rgs);
        vector<int> cnt(top + 1, 0); for (int v : rgs) cnt[v]++;
        Part p(cnt.begin(), cnt.end()); sort(p.rbegin(), p.rend()); Qt.push_back(id[p]); return;
      }
      for (int v = 0; v <= top + 1; ++v) { rgs[i] = v; gen(i + 1, max(top, v)); }
    };
    rgs[0] = 0; gen(1, 0);
    for (int b = 0; b < m; ++b) {
      vector<int> P(k); int pos = 0; for (int j = 0; j < (int)all[b].size(); ++j) for (int t = 0; t < all[b][j]; ++t) P[pos++] = j;
      for (size_t q = 0; q < Qs.size(); ++q) {
        int par[64]; for (int i = 0; i < 2 * k; ++i) par[i] = i;
        auto f = [&](int x) { while (par[x] != x) x = par[x] = par[par[x]]; return x; };
        // nodes: k elements; union along P blocks and Q blocks
        int firstP[32], firstQ[32]; for (int i = 0; i < 32; ++i) firstP[i] = firstQ[i] = -1;
        for (int i = 0; i < k; ++i) {
          if (firstP[P[i]] < 0) firstP[P[i]] = i; else par[f(i)] = f(firstP[P[i]]);
          int qb = Qs[q][i]; if (firstQ[qb] < 0) firstQ[qb] = i; else par[f(i)] = f(firstQ[qb]);
        }
        map<int, int> sz; for (int i = 0; i < k; ++i) sz[f(i)]++;
        Part a; for (auto &kv : sz) a.push_back(kv.second); sort(a.rbegin(), a.rend());
        T[b][Qt[q]].insert(id[a]);
      }
    }
    int one = m - 1;  // all-ones partition is last
    // closure of {x, one}
    vector<set<int>> cl(m);
    for (int x = 0; x < m; ++x) {
      set<int> M = {x, one}; bool ch = true;
      while (ch) { ch = false; vector<int> v(M.begin(), M.end());
        for (int a : v) for (int b : v) for (int z : T[a][b]) if (!M.count(z)) { M.insert(z); ch = true; } }
      cl[x] = M;
    }
    bool unionok = true;
    for (int a = 0; a < m; ++a) for (int b = 0; b < m; ++b) for (int z : T[a][b])
      if (!cl[a].count(z) && !cl[b].count(z)) unionok = false;
    int mismatch = 0;
    for (int a = 0; a < one; ++a) for (int b = 0; b < one; ++b)
      if ((bool)cl[b].count(a) != le(all[a], all[b])) mismatch++;
    // also strict-inequality variant, to see if it would matter
    int strictdiff = 0;
    for (int a = 0; a < one; ++a) for (int b = 0; b < one; ++b) if (a != b) {
      bool s = le(all[a], all[b]) && smin(all[a]) > smin(all[b]);
      if (s != le(all[a], all[b])) strictdiff++;
    }
    printf("k=%d types=%d union_property=%s order_mismatches=%d pairs_where_strict_differs=%d\n",
           k, m - 1, unionok ? "yes" : "NO", mismatch, strictdiff);
    fflush(stdout);
  }
  return 0;
}

// ---------- antichain counting ----------
struct M4 { uint64_t w[4]; bool operator==(const M4 &o) const { return !memcmp(w, o.w, 32); } };
struct H { size_t operator()(const M4 &m) const { uint64_t h = 1469598103934665603ULL; for (int i = 0; i < 4; ++i) { h ^= m.w[i]; h *= 1099511628211ULL; h ^= h >> 29; } return h; } };
int N; vector<M4> nb;  // open neighbourhoods in comparability graph
unordered_map<M4, u128, H> memo;
static inline bool tst(const M4 &m, int i) { return m.w[i >> 6] >> (i & 63) & 1; }
static inline int pc(const M4 &m) { int c = 0; for (int i = 0; i < 4; ++i) c += __builtin_popcountll(m.w[i]); return c; }
u128 cnt(M4 s);
u128 conn(M4 s) {  // s connected, nonempty
  auto it = memo.find(s); if (it != memo.end()) return it->second;
  int best = -1, bd = -1;
  for (int i = 0; i < N; ++i) if (tst(s, i)) {
    int d = 0; for (int j = 0; j < 4; ++j) d += __builtin_popcountll(nb[i].w[j] & s.w[j]);
    if (d > bd) { bd = d; best = i; }
  }
  M4 a = s, b = s; a.w[best >> 6] &= ~(1ULL << (best & 63));
  for (int j = 0; j < 4; ++j) b.w[j] = a.w[j] & ~nb[best].w[j];
  u128 r = cnt(a) + cnt(b);
  memo[s] = r; return r;
}
u128 cnt(M4 s) {
  u128 r = 1;
  while (pc(s)) {
    int v = -1; for (int j = 0; j < 4 && v < 0; ++j) if (s.w[j]) v = j * 64 + __builtin_ctzll(s.w[j]);
    M4 comp = {{0, 0, 0, 0}}, fr = comp; fr.w[v >> 6] |= 1ULL << (v & 63);
    while (pc(fr)) {
      M4 nf = {{0, 0, 0, 0}};
      for (int i = 0; i < N; ++i) if (tst(fr, i)) for (int j = 0; j < 4; ++j) nf.w[j] |= nb[i].w[j];
      for (int j = 0; j < 4; ++j) { comp.w[j] |= fr.w[j]; nf.w[j] &= s.w[j] & ~comp.w[j]; }
      fr = nf;
    }
    for (int j = 0; j < 4; ++j) s.w[j] &= ~comp.w[j];
    if (pc(comp) == 1) r *= 2; else r *= conn(comp);
  }
  return r;
}
string str(u128 x) { if (!x) return "0"; string s; while (x) { s += char('0' + x % 10); x /= 10; } reverse(s.begin(), s.end()); return s; }

int countmode(int K, int K0) {
  for (int k = K0; k <= K; ++k) {
    vector<Part> t = types(k); N = t.size();
    if (N > 256) { puts("too big"); return 1; }
    nb.assign(N, M4{{0, 0, 0, 0}});
    long edges = 0;
    for (int i = 0; i < N; ++i) for (int j = 0; j < N; ++j) if (i != j && (le(t[i], t[j]) || le(t[j], t[i]))) { nb[i].w[j >> 6] |= 1ULL << (j & 63); edges++; }
    // sanity: antisymmetry + transitivity of my order
    for (int i = 0; i < N; ++i) for (int j = 0; j < N; ++j) if (i != j && le(t[i], t[j]) && le(t[j], t[i])) { puts("NOT ANTISYMMETRIC"); return 1; }
    if (k <= 12) for (int i = 0; i < N; ++i) for (int j = 0; j < N; ++j) if (le(t[i], t[j])) for (int l = 0; l < N; ++l) if (le(t[j], t[l]) && !le(t[i], t[l])) { puts("NOT TRANSITIVE"); return 1; }
    memo.clear();
    M4 all = {{0, 0, 0, 0}}; for (int i = 0; i < N; ++i) all.w[i >> 6] |= 1ULL << (i & 63);
    u128 r = cnt(all);
    printf("k=%d types=%d comparable_pairs=%ld antichains=%s memo=%zu\n", k, N, edges / 2, str(r).c_str(), memo.size());
    fflush(stdout);
  }
  return 0;
}
int main(int argc, char **argv) {
  string m = argv[1]; int K = atoi(argv[2]);
  if (m == "join") return joinmode(K);
  return countmode(K, argc > 3 ? atoi(argv[3]) : 1);
}
