// Independent audit code for proper 4-colourings of Z^2 x C_3 (written from scratch).
// Modes:
//   slab brute            : raw-vertex brute force counts vs tile transfer counts on small boxes
//   slab rho free L w      : Perron bounds for free column transfer of L tiles (w=1 weighted ends, 0 plain)
//   slab rho cyc L 0       : Perron bounds for cyclic column transfer of L tiles
// Rigorous part: final Collatz-Wielandt min/max of (Mv)_y / v_y with an exact integer vector v.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64; typedef unsigned __int128 u128;

int tile[24][3]; int unused_[24]; bool comp[24][24]; int wgt[24][24];
vector<int> nb[24];
int tileIndex(int a, int b, int c) { for (int t = 0; t < 24; t++) if (tile[t][0]==a&&tile[t][1]==b&&tile[t][2]==c) return t; return -1; }
int permTile[24][24]; // permTile[s][t]: apply colour perm that sends tile s to tile 0 (012, unused 3) to tile t

void setup() {
  int k = 0;
  for (int a = 0; a < 4; a++) for (int b = 0; b < 4; b++) for (int c = 0; c < 4; c++)
    if (a != b && b != c && a != c) { tile[k][0]=a; tile[k][1]=b; tile[k][2]=c; unused_[k] = 6-a-b-c; k++; }
  for (int t = 0; t < 24; t++) for (int u = 0; u < 24; u++) {
    comp[t][u] = tile[t][0]!=tile[u][0] && tile[t][1]!=tile[u][1] && tile[t][2]!=tile[u][2];
    if (comp[t][u]) nb[t].push_back(u);
    // weight: e = p_t^{-1} p_u on positions 0..3
    int pt[4] = {tile[t][0],tile[t][1],tile[t][2],unused_[t]}, pu[4] = {tile[u][0],tile[u][1],tile[u][2],unused_[u]};
    int inv[4]; for (int i = 0; i < 4; i++) inv[pt[i]] = i;
    int e[4]; for (int i = 0; i < 4; i++) e[i] = inv[pu[i]];
    bool invol = true; for (int i = 0; i < 4; i++) if (e[e[i]] != i) invol = false;
    wgt[t][u] = (e[3]==3) ? 5 : (invol ? 2 : 1);
  }
  for (int s = 0; s < 24; s++) {
    int pi[4]; pi[tile[s][0]]=0; pi[tile[s][1]]=1; pi[tile[s][2]]=2; pi[unused_[s]]=3;
    for (int t = 0; t < 24; t++) permTile[s][t] = tileIndex(pi[tile[t][0]], pi[tile[t][1]], pi[tile[t][2]]);
  }
}

// ---------------- brute force ----------------
// raw vertex colouring count of P_m x P_n x C_3 by backtracking over vertices
long long bruteRaw(int m, int n) {
  int V = m*n*3; vector<int> col(V, -1);
  auto id = [&](int x,int y,int l){ return (x*n+y)*3+l; };
  vector<vector<int>> prev(V);
  for (int x=0;x<m;x++) for (int y=0;y<n;y++) for (int l=0;l<3;l++) {
    int v = id(x,y,l);
    auto add=[&](int w){ if (w < v) prev[v].push_back(w); };
    if (x>0) add(id(x-1,y,l)); if (y>0) add(id(x,y-1,l));
    for (int l2=0;l2<3;l2++) if (l2!=l) add(id(x,y,l2));
  }
  long long cnt = 0;
  function<void(int)> rec = [&](int v) {
    if (v == V) { cnt++; return; }
    for (int c = 0; c < 4; c++) { bool ok = true; for (int w : prev[v]) if (col[w]==c) { ok=false; break; } if (ok) { col[v]=c; rec(v+1); } }
    col[v] = -1;
  };
  rec(0); return cnt;
}
// tile-level count via transfer on columns of n tiles (free), m columns
long long tileTransfer(int m, int n) {
  // enumerate paths of n tiles
  vector<vector<int>> P; vector<int> cur;
  function<void()> gen = [&]() { if ((int)cur.size()==n) { P.push_back(cur); return; }
    for (int t=0;t<24;t++) if (cur.empty() || comp[cur.back()][t]) { cur.push_back(t); gen(); cur.pop_back(); } };
  gen();
  vector<long long> v(P.size(), 1);
  for (int step = 1; step < m; step++) {
    vector<long long> w(P.size(), 0);
    for (size_t i=0;i<P.size();i++) for (size_t j=0;j<P.size();j++) {
      bool ok = true; for (int k=0;k<n;k++) if (!comp[P[i][k]][P[j][k]]) { ok=false; break; }
      if (ok) w[i] += v[j];
    }
    v = w;
  }
  long long s = 0; for (auto x : v) s += x; return s;
}

// ---------------- transfer on normalized states ----------------
// state y = (y_0=0, y_1..y_{L-1}); index over digits y_1..y_{L-1} base 24, y_1 most significant
int L; bool cyc; bool weighted; size_t S; // S = 24^(L-1)
vector<char> valid;
size_t pw24[10];
void buildValid() {
  S = 1; for (int i = 0; i < L-1; i++) S *= 24;
  pw24[0]=1; for (int i=1;i<10;i++) pw24[i]=pw24[i-1]*24;
  valid.assign(S, 0);
  for (size_t idx = 0; idx < S; idx++) {
    int d[10]; d[0]=0; size_t r = idx; for (int i = L-1; i >= 1; i--) { d[i] = r % 24; r /= 24; }
    bool ok = true; for (int i = 0; i+1 < L; i++) if (!comp[d[i]][d[i+1]]) { ok=false; break; }
    if (ok && cyc && L > 2 && !comp[d[L-1]][d[0]]) ok = false;
    valid[idx] = ok;
  }
}
// digit at position p (1..L-1) of index
inline int digit(size_t idx, int p) { return (idx / pw24[L-1-p]) % 24; }

template<class T> void matvec(const vector<T>& v, vector<T>& out) {
  // build U[y_?]: step 0: sum over x_0 in nb[0]: U(x_1..x_{L-1}) = sum_{x0} w0(x0) v(norm(x0,x1..))
  vector<T> U(S, 0), U2(S);
  for (int x0 : nb[0]) {
    T w0 = weighted ? (T)wgt[x0][0] : (T)1;
    const int* pm = permTile[x0];
    for (size_t idx = 0; idx < S; idx++) {
      // permuted index of (x1..x_{L-1}) under pm
      size_t r = idx, j = 0, mul = 1;
      for (int p = L-1; p >= 1; p--) { j += pm[r % 24] * mul; r /= 24; mul *= 24; }
      T val = v[j];
      if (val) U[idx] += w0 * val;
    }
  }
  // steps p=1..L-1: replace x_p by y_p: U'(..y_p..) = sum_{x_p ~ y_p} U(..x_p..)
  for (int p = 1; p <= L-1; p++) {
    size_t st = pw24[L-1-p];
    fill(U2.begin(), U2.end(), (T)0);
    for (size_t idx = 0; idx < S; idx++) {
      T val = U[idx]; if (!val) continue;
      int xp = (idx / st) % 24; size_t base = idx - xp*st;
      bool last = (p == L-1);
      for (int yp : nb[xp]) {
        T f = (weighted && last) ? (T)wgt[xp][yp] : (T)1;
        U2[base + yp*st] += f * val;
      }
    }
    swap(U, U2);
  }
  out.assign(S, 0);
  for (size_t i = 0; i < S; i++) if (valid[i]) out[i] = U[i];
}

int main(int argc, char** argv) {
  setup();
  string mode = argv[1];
  if (mode == "brute") {
    int deg = nb[0].size(); printf("tiles=24 degree=%d\n", deg);
    int sz[][2] = {{1,1},{1,2},{1,3},{2,2},{2,3},{3,3}};
    for (auto& s : sz) {
      long long a = bruteRaw(s[0], s[1]), b = tileTransfer(s[0], s[1]), c = tileTransfer(s[1], s[0]);
      printf("box %dx%d: raw=%lld tile(m,n)=%lld tile(n,m)=%lld %s\n", s[0], s[1], a, b, c, (a==b&&b==c)?"OK":"MISMATCH");
    }
    return 0;
  }
  cyc = (mode == "cyc"); L = atoi(argv[2]); weighted = atoi(argv[3]);
  buildValid();
  size_t nv = 0; for (auto c : valid) nv += c;
  printf("L=%d %s weighted=%d normalized states=%zu (x24 = %zu)\n", L, cyc?"cyclic":"free", weighted, nv, nv*24);
  vector<REAL> v(S), w;
  for (size_t i = 0; i < S; i++) v[i] = valid[i] ? 1.0 : 0.0;
  double lam = 0;
  int iters = atoi(argc > 4 ? argv[4] : "60");
  for (int it = 0; it < iters; it++) {
    matvec(v, w);
    REAL mx = 0; for (REAL x : w) mx = max(mx, x);
    lam = mx; for (size_t i = 0; i < S; i++) v[i] = w[i] / mx;
  }
  printf("power-iteration estimate %.10f\n", lam);
  if (getenv("ESTONLY")) return 0;
  // integer vector
  vector<u64> vi(S, 0);
  for (size_t i = 0; i < S; i++) if (valid[i]) { double x = v[i] * 1e9; vi[i] = (u64)llround(x); if (vi[i] < 1) vi[i] = 1; }
  vector<u64> wi; matvec(vi, wi);
  // min and max of wi/vi over valid, exact
  u64 an = 0, ad = 1, bn = 0, bd = 0; bool first = true; // min a, max b
  for (size_t i = 0; i < S; i++) if (valid[i]) {
    u64 n_ = wi[i], d_ = vi[i];
    if (first) { an = bn = n_; ad = bd = d_; first = false; continue; }
    if ((u128)n_ * ad < (u128)an * d_) { an = n_; ad = d_; }
    if ((u128)n_ * bd > (u128)bn * d_) { bn = n_; bd = d_; }
  }
  printf("EXACT min ratio %llu/%llu = %.10f\n", an, ad, (double)an/ad);
  printf("EXACT max ratio %llu/%llu = %.10f\n", bn, bd, (double)bn/bd);
  return 0;
}
