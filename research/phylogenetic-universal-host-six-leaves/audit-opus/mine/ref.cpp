// Independent referee code for six-leaf agreement (written from scratch by audit).
// Modes:
//   ref enum N            : enumerate unrooted binary shapes by leaf insertion, print counts 4..N
//   ref pairs N file      : check every line "host opponent": host shape coverage + no agreeing 6-set
//   ref search N file secs seed : for each host word (first token) in file, adversarial search for an avoider
#include <bits/stdc++.h>
using namespace std;

struct Tree {
  int n = 0;                 // leaves 0..n-1
  vector<vector<int>> adj;   // nodes
};

// Parse nested-parenthesis word. 'x' => next label in reading order; letter => explicit.
static bool parseWord(const string& s, int n, Tree& T, string& err) {
  T = Tree(); T.n = n; T.adj.assign(n, {});
  int nextx = 0; size_t pos = 0; vector<int> seen(n, 0);
  function<int(int)> rec = [&](int depth) -> int {
    if (pos >= s.size()) { err = "eof"; return -1; }
    char c = s[pos];
    if (c == '(') {
      pos++;
      int id = T.adj.size(); T.adj.push_back({});
      vector<int> ch;
      while (pos < s.size() && s[pos] != ')') { int k = rec(depth + 1); if (k < 0) return -1; ch.push_back(k); }
      if (pos >= s.size()) { err = "unbalanced"; return -1; }
      pos++;
      if (depth > 0 && ch.size() != 2) { err = "inner arity"; return -1; }
      if (depth == 0 && ch.size() != 2 && ch.size() != 3) { err = "top arity"; return -1; }
      for (int k : ch) { T.adj[id].push_back(k); T.adj[k].push_back(id); }
      return id;
    }
    int lab;
    if (c == 'x') lab = nextx++;
    else if (c >= 'a' && c <= 'z') lab = c - 'a';
    else { err = string("bad char ") + c; return -1; }
    pos++;
    if (lab >= n || seen[lab]) { err = "label range/dup"; return -1; }
    seen[lab] = 1; return lab;
  };
  int root = rec(0);
  if (root < 0) return false;
  if (pos != s.size()) { err = "trailing"; return false; }
  for (int i = 0; i < n; i++) if (!seen[i]) { err = "missing label"; return false; }
  if (root < n) { err = "root leaf"; return false; }
  if (T.adj[root].size() == 2) { // suppress degree-2 root
    int a = T.adj[root][0], b = T.adj[root][1];
    for (auto& x : T.adj[a]) if (x == root) x = b;
    for (auto& x : T.adj[b]) if (x == root) x = a;
    T.adj[root].clear();
    // compact: move last node into root slot
    int last = T.adj.size() - 1;
    if (last != root) {
      T.adj[root] = T.adj[last];
      for (int y : T.adj[root]) for (auto& x : T.adj[y]) if (x == last) x = root;
    }
    T.adj.pop_back();
  }
  if ((int)T.adj.size() != 2 * n - 2) { err = "node count"; return false; }
  for (int i = 0; i < (int)T.adj.size(); i++) {
    size_t d = T.adj[i].size();
    if (i < n && d != 1) { err = "leaf deg"; return false; }
    if (i >= n && d != 3) { err = "internal deg"; return false; }
  }
  // connectivity
  vector<int> vis(T.adj.size(), 0); vector<int> st{0}; vis[0] = 1; int cnt = 1;
  while (!st.empty()) { int u = st.back(); st.pop_back(); for (int v : T.adj[u]) if (!vis[v]) { vis[v] = 1; cnt++; st.push_back(v); } }
  if (cnt != (int)T.adj.size()) { err = "disconnected"; return false; }
  return true;
}

// rooted canonical string of subtree at v coming from parent p
static string canonR(const Tree& T, int v, int p) {
  if (v < T.n) return "x";
  vector<string> c;
  for (int w : T.adj[v]) if (w != p) c.push_back(canonR(T, w, v));
  sort(c.begin(), c.end());
  string r = "(";
  for (auto& x : c) r += x;
  return r + ")";
}
// unrooted canonical: min over edges of sorted pair of rooted canons
static string canonU(const Tree& T) {
  string best;
  bool first = true;
  for (int u = 0; u < (int)T.adj.size(); u++)
    for (int v : T.adj[u]) if (u < v) {
      string a = canonR(T, u, v), b = canonR(T, v, u);
      if (b < a) swap(a, b);
      string s = "[" + a + "|" + b + "]";
      if (first || s < best) { best = s; first = false; }
    }
  return best;
}

static void distances(const Tree& T, vector<vector<int>>& D) {
  int N = T.adj.size(); D.assign(T.n, vector<int>(N, -1));
  for (int s = 0; s < T.n; s++) {
    deque<int> q{s}; D[s][s] = 0;
    while (!q.empty()) { int u = q.front(); q.pop_front(); for (int v : T.adj[u]) if (D[s][v] < 0) { D[s][v] = D[s][u] + 1; q.push_back(v); } }
  }
}

struct Q6 {
  int n;
  vector<array<int, 4>> quads;
  map<array<int,4>, int> qidx;
  vector<array<int, 15>> six;
  void init(int n_) {
    n = n_;
    for (int a = 0; a < n; a++) for (int b = a + 1; b < n; b++) for (int c = b + 1; c < n; c++) for (int d = c + 1; d < n; d++) {
      qidx[{a, b, c, d}] = quads.size(); quads.push_back({a, b, c, d});
    }
    vector<int> s(6);
    function<void(int,int)> rec = [&](int k, int start) {
      if (k == 6) {
        array<int, 15> q; int t = 0;
        for (int i = 0; i < 6; i++) for (int j = i + 1; j < 6; j++) for (int k2 = j + 1; k2 < 6; k2++) for (int l = k2 + 1; l < 6; l++)
          q[t++] = qidx[{s[i], s[j], s[k2], s[l]}];
        six.push_back(q); return;
      }
      for (int x = start; x < n; x++) { s[k] = x; rec(k + 1, x + 1); }
    };
    rec(0, 0);
  }
};

// quartet topology 0: ab|cd, 1: ac|bd, 2: ad|bc
static void quartets(const Tree& T, const Q6& Q, vector<char>& out) {
  vector<vector<int>> D; distances(T, D);
  out.resize(Q.quads.size());
  for (size_t i = 0; i < Q.quads.size(); i++) {
    auto [a, b, c, d] = Q.quads[i];
    int s0 = D[a][b] + D[c][d], s1 = D[a][c] + D[b][d], s2 = D[a][d] + D[b][c];
    out[i] = (s0 < s1 && s0 < s2) ? 0 : (s1 < s2 ? 1 : 2);
  }
}

// number of 6-sets on which all 15 quartets agree (=> identical restriction)
static long agreeCount(const vector<char>& qa, const vector<char>& qb, const Q6& Q, bool stopFirst) {
  long cnt = 0;
  for (auto& s : Q.six) {
    bool ok = true;
    for (int q : s) if (qa[q] != qb[q]) { ok = false; break; }
    if (ok) { cnt++; if (stopFirst) return cnt; }
  }
  return cnt;
}

// ---------- shape enumeration by leaf insertion ----------
static Tree insertLeaf(const Tree& T, int u, int v) {
  // relabel: new leaf gets index n, internal nodes shift by +1
  Tree R; R.n = T.n + 1; int N = T.adj.size();
  auto mp = [&](int x) { return x < T.n ? x : x + 1; };
  R.adj.assign(N + 2, {});
  for (int x = 0; x < N; x++) for (int y : T.adj[x]) R.adj[mp(x)].push_back(mp(y));
  int nu = mp(u), nv = mp(v), leaf = T.n, mid = N + 1;
  for (auto& y : R.adj[nu]) if (y == nv) y = mid;
  for (auto& y : R.adj[nv]) if (y == nu) y = mid;
  R.adj[mid] = {nu, nv, leaf};
  R.adj[leaf] = {mid};
  return R;
}

static Tree star3() { Tree T; T.n = 3; T.adj = {{3}, {3}, {3}, {0, 1, 2}}; return T; }

static map<string, Tree> enumShapes(int N, bool print) {
  map<string, Tree> cur; Tree t = star3(); cur[canonU(t)] = t;
  for (int n = 4; n <= N; n++) {
    map<string, Tree> nxt;
    for (auto& [k, T] : cur)
      for (int u = 0; u < (int)T.adj.size(); u++) for (int v : T.adj[u]) if (u < v) {
        Tree R = insertLeaf(T, u, v); string c = canonU(R);
        if (!nxt.count(c)) nxt[c] = R;
      }
    cur.swap(nxt);
    if (print) printf("n=%d shapes=%zu\n", n, cur.size());
  }
  return cur;
}

// ---------- adversarial search ----------
static mt19937_64 rng;
static int rnd(int k) { return uniform_int_distribution<int>(0, k - 1)(rng); }

static void compSide(const Tree& T, int s, int p, vector<char>& in) { // mark component of s avoiding p
  vector<int> st{s}; in[s] = 1;
  while (!st.empty()) { int u = st.back(); st.pop_back(); for (int w : T.adj[u]) if (w != p && !in[w]) { in[w] = 1; st.push_back(w); } }
}
static void repl(vector<int>& v, int a, int b) { for (auto& x : v) if (x == a) { x = b; return; } }

static bool spr(Tree& T) {
  int N = T.adj.size();
  int p = T.n + rnd(N - T.n);            // internal node to detach
  int s = T.adj[p][rnd(3)];
  int a = -1, b = -1; for (int w : T.adj[p]) if (w != s) { if (a < 0) a = w; else b = w; }
  vector<char> in(N, 0); compSide(T, s, p, in); in[p] = 1;
  vector<pair<int,int>> edges;
  for (int u = 0; u < N; u++) if (!in[u]) for (int v : T.adj[u]) if (u < v && !in[v]) edges.push_back({u, v});
  // after reconnecting a-b, edge (a,b) exists; exclude it (no-op)
  vector<pair<int,int>> cand;
  for (auto e : edges) cand.push_back(e);
  cand.push_back({min(a,b), max(a,b)});
  if (cand.size() <= 1) return false;
  auto e = cand[rnd(cand.size() - 1)]; // last is the no-op edge
  repl(T.adj[a], p, b); repl(T.adj[b], p, a);
  int c = e.first, d = e.second;
  repl(T.adj[c], d, p); repl(T.adj[d], c, p);
  T.adj[p] = {s, c, d};
  return true;
}
static void swapLeaves(Tree& T) {
  int x = rnd(T.n), y = rnd(T.n); if (x == y) return;
  int px = T.adj[x][0], py = T.adj[y][0];
  if (px == py) return;
  repl(T.adj[px], x, y); repl(T.adj[py], y, x);
  T.adj[x][0] = py; T.adj[y][0] = px;
}
static Tree randomTree(int n) {
  Tree T = star3();
  // random labelled tree by random leaf insertion, then random label permutation
  for (int k = 4; k <= n; k++) {
    vector<pair<int,int>> E;
    for (int u = 0; u < (int)T.adj.size(); u++) for (int v : T.adj[u]) if (u < v) E.push_back({u, v});
    auto e = E[rnd(E.size())]; T = insertLeaf(T, e.first, e.second);
  }
  for (int i = 0; i < 3 * n; i++) swapLeaves(T);
  return T;
}

int main(int argc, char** argv) {
  string mode = argv[1]; int n = atoi(argv[2]);
  if (mode == "enum") { enumShapes(n, true); return 0; }
  Q6 Q; Q.init(n);
  if (mode == "pairs") {
    auto shapes = enumShapes(n, false);
    printf("enumerated shapes at n=%d: %zu\n", n, shapes.size());
    ifstream f(argv[3]); string h, o; set<string> covered; long lines = 0, avoid = 0, star = 0, bad = 0;
    vector<string> starred;
    while (f >> h >> o) {
      lines++; Tree H, U; string err;
      if (!parseWord(h, n, H, err)) { printf("BAD host line %ld %s\n", lines, err.c_str()); bad++; continue; }
      string c = canonU(H);
      if (!shapes.count(c)) { printf("host not a shape?? line %ld\n", lines); bad++; }
      if (covered.count(c)) { printf("DUP host line %ld\n", lines); bad++; }
      covered.insert(c);
      if (o == "*") { star++; starred.push_back(h); continue; }
      if (!parseWord(o, n, U, err)) { printf("BAD opp line %ld %s\n", lines, err.c_str()); bad++; continue; }
      vector<char> qa, qb; quartets(H, Q, qa); quartets(U, Q, qb);
      long ag = agreeCount(qa, qb, Q, true);
      if (ag) { printf("AGREES line %ld\n", lines); bad++; } else avoid++;
    }
    long missing = 0; for (auto& [k, T] : shapes) if (!covered.count(k)) missing++;
    printf("lines=%ld avoiders_verified=%ld starred=%ld bad=%ld shapes_missing=%ld\n", lines, avoid, star, bad, missing);
    return 0;
  }
  if (mode == "search") {
    // argv[3] file of host words (first token), argv[4] seconds per host, argv[5] seed
    ifstream f(argv[3]); double secs = atof(argv[4]); rng.seed(atoll(argv[5]));
    string line;
    while (getline(f, line)) {
      if (line.empty()) continue;
      string h = line.substr(0, line.find(' '));
      Tree H; string err; if (!parseWord(h, n, H, err)) { printf("bad %s\n", err.c_str()); continue; }
      vector<char> qa; quartets(H, Q, qa);
      auto t0 = chrono::steady_clock::now(); long best = LONG_MAX; long iters = 0; int restarts = 0; bool found = false;
      while (chrono::duration<double>(chrono::steady_clock::now() - t0).count() < secs && !found) {
        restarts++;
        Tree U = randomTree(n); vector<char> qb; quartets(U, Q, qb);
        long cur = agreeCount(qa, qb, Q, false); int stale = 0;
        while (stale < 4000 && chrono::duration<double>(chrono::steady_clock::now() - t0).count() < secs) {
          Tree V = U; int mv = rnd(3);
          if (mv == 0) swapLeaves(V); else spr(V);
          if (rnd(4) == 0) spr(V);
          quartets(V, Q, qb); long c = agreeCount(qa, qb, Q, false); iters++;
          if (c <= cur) { if (c < cur) stale = 0; else stale++; U = V; cur = c; } else stale++;
          if (cur < best) best = cur;
          if (cur == 0) { found = true; break; }
        }
      }
      printf("%s best_agreeing6=%ld %s iters=%ld restarts=%d\n", h.c_str(), best, found ? "AVOIDER_FOUND" : "none", iters, restarts);
      fflush(stdout);
    }
    return 0;
  }
}
