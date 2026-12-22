// Search of the third referee: all gluing tables of ideal tetrahedra with one edge
// of degree five, one of degree seven, all others of degree six, and volume
// deficit at most CUTOFF.
//
//   g++ -O2 -std=c++17 search.cpp -o search
//   ./search o|n CUTOFF ORDER GUARD [FILE]
//
//   o       orientable manifolds (face maps that reverse orientation)
//   n       all face maps
//   ORDER   1: glue the face with the largest angle error next
//           2: glue the face with the fewest possible gluings next
//   GUARD   largest number of tetrahedra. A run with GUARD HITS above 0 proves nothing.
//   FILE    receives the distinct inequalities, for leafballs.py
//
// It was written from the text of extension.md and proof.md, before its author read
// the other programs. A table stores for each face the neighbour and the vertex map,
// and for each tetrahedron the set of its edges that belong to the edge of degree
// seven ("marks"). A branch ends if
//   * the degrees, or a reversed edge, make a completion impossible,
//   * a path of full length has both its ends on one face,
//   * the two exposed faces carry paths of lengths 1, 3 and 5 (Step 2 of extension.md),
//   * the dual lower bound for the deficit exceeds CUTOFF, or
//   * an isomorphic state was treated before.
// Everything is in double precision. leafballs.py then proves the inequalities.
#include <bits/stdc++.h>
using namespace std;
static const double PI = acos(-1.0), R = PI / 3;
static bool ORI;
static double CUT;
static int STRAT, GUARD;
static FILE *LF;
static double lc[40];
static double Lob(double t) { // t in [0,pi]
  if (t <= 0 || t >= PI) return 0;
  bool neg = false;
  if (t > PI / 2) {
    t = PI - t;
    neg = true;
  }
  double x = (t / PI) * (t / PI), s = 0;
  for (int k = 32; k >= 1; k--) s = (s + lc[k]) * x;
  double v = t * (1 - log(2 * t) + s);
  return neg ? -v : v;
}
static double V3; // volume of the regular ideal tetrahedron
struct KV {
  double v, g[3], c[3];
};
static KV Kf(const double *w) { // sup and gradient (theta-R), cotangents
  KV r;
  double m = max({w[0], w[1], w[2]});
  double s[3];
  for (int i = 0; i < 3; i++) s[i] = exp(w[i] - m);
  double sw = w[0] + w[1] + w[2];
  int b = 0;
  for (int i = 1; i < 3; i++)
    if (w[i] > w[b]) b = i;
  int p = (b + 1) % 3, q = (b + 2) % 3;
  double th[3];
  if (s[p] + s[q] <= s[b] * (1 + 1e-12)) {
    th[b] = PI;
    th[p] = th[q] = 0;
    r.v = -V3 + w[b] * PI - R * sw;
    for (int i = 0; i < 3; i++) {
      r.g[i] = th[i] - R;
      r.c[i] = 0;
    }
    return r;
  }
  // half-angle formulas
  double S = (s[0] + s[1] + s[2]) / 2;
  double rr = sqrt((S - s[0]) * (S - s[1]) * (S - s[2]) / S);
  for (int i = 0; i < 3; i++) {
    th[i] = 2 * atan2(rr, S - s[i]);
    double t2 = rr / (S - s[i]);
    r.c[i] = (1 - t2 * t2) / (2 * t2);
  }
  r.v = -V3;
  for (int i = 0; i < 3; i++) {
    r.v += Lob(th[i]) + w[i] * (th[i] - R);
    r.g[i] = th[i] - R;
  }
  return r;
}
static const int EI[4][4] = {{-1, 0, 1, 2}, {0, -1, 3, 4}, {1, 3, -1, 5}, {2, 4, 5, -1}};
static const int EV[6][2] = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}};
static inline int slot(int e) { return e < 3 ? e : 5 - e; }
struct G {
  int8_t t;
  int8_t p[4];
}; // neighbour (-1: free) and vertex map
struct Tab {
  int n;
  G g[48][4];
  int8_t s[48];
  uint8_t mark[48];
};
static int parity(const int8_t *p) {
  int c = 0;
  for (int i = 0; i < 4; i++)
    for (int j = i + 1; j < 4; j++) c ^= p[i] > p[j];
  return c ? -1 : 1;
}
static bool stage5 = false; // true while the edge of degree five is being closed
struct Comp {
  int len;
  bool closed;
  int marked;
  int end[2][3]; /*t,face,edge*/
};
struct Info {
  vector<Comp> c;
  int id[48][6];
  int five, marked;
  int seven;
  bool mopen;
  vector<int> closed;
};
static bool analyse(const Tab &T, Info &I) { // false when inconsistent
  I.c.clear();
  I.closed.clear();
  for (int t = 0; t < T.n; t++)
    for (int e = 0; e < 6; e++) I.id[t][e] = -1;
  I.five = 0;
  I.marked = 0;
  I.seven = -1;
  I.mopen = false;
  for (int t = 0; t < T.n; t++)
    for (int e = 0; e < 6; e++)
      if (I.id[t][e] < 0) {
        Comp C;
        C.len = 1;
        C.closed = false;
        int k = I.c.size();
        I.id[t][e] = k;
        bool m0 = T.mark[t] >> e & 1;
        C.marked = m0;
        int a0 = EV[e][0], b0 = EV[e][1], c0 = -1, d0 = -1;
        for (int v = 0; v < 4; v++)
          if (v != a0 && v != b0) {
            if (c0 < 0) c0 = v;
            else d0 = v;
          }
        for (int dir = 0; dir < 2 && !C.closed; dir++) {
          int u = t, a = a0, b = b0, c = dir ? d0 : c0,
              d = dir ? c0 : d0; // leave through face opposite c
          while (true) {
            const G &g = T.g[u][c];
            if (g.t < 0) {
              C.end[dir][0] = u;
              C.end[dir][1] = c;
              C.end[dir][2] = EI[a][b];
              break;
            }
            int na = g.p[a], nb = g.p[b], nc = g.p[d], nd = g.p[c];
            u = g.t;
            a = na;
            b = nb;
            c = nc;
            d = nd;
            if (u == t && EI[a][b] == e) { // returned
              if (!(c == c0)) {
                fprintf(stderr, "bad return\n");
                exit(3);
              }
              if (a != a0) return false;
              C.closed = true;
              break;
            }
            int ne = EI[a][b];
            if (I.id[u][ne] >= 0) {
              fprintf(stderr, "trace\n");
              exit(3);
            }
            I.id[u][ne] = k;
            C.len++;
            if (((T.mark[u] >> ne) & 1) != m0) return false;
          }
        }
        I.c.push_back(C);
      }
  int cnt = 0;
  for (size_t k = 0; k < I.c.size(); k++) {
    auto &C = I.c[k];
    if ((int)k == I.id[0][0]) {
      if (C.marked) return false;
      if (C.closed ? C.len != 5 : C.len > 5) return false;
      continue;
    }
    if (stage5) continue;
    if (C.marked) {
      cnt += C.len;
      if (C.closed) {
        if (C.len != 7) return false;
        I.seven = k;
      } else I.mopen = true;
    } else {
      if (C.closed) {
        if (C.len != 6) return false;
        I.closed.push_back(k);
      } else if (C.len > 6) return false;
    }
  }
  if (cnt > 7) return false;
  I.marked = cnt;
  if (I.seven >= 0 && I.mopen) return false;
  return true;
}
// canonical code anchored at the degree five edge
static string code(const Tab &T, const Info &I) {
  string best;
  int k5 = I.id[0][0];
  vector<int> idx(T.n), ord(T.n);
  vector<array<int8_t, 4>> lab(T.n); // lab[t][new]=old
  for (int t = 0; t < T.n; t++)
    for (int e = 0; e < 6; e++)
      if (I.id[t][e] == k5)
        for (int z = 0; z < 4; z++) {
          int a = EV[e][0], b = EV[e][1], c = -1, d = -1;
          for (int v = 0; v < 4; v++)
            if (v != a && v != b) {
              if (c < 0) c = v;
              else d = v;
            }
          if (z & 1) swap(a, b);
          if (z & 2) swap(c, d);
          fill(idx.begin(), idx.end(), -1);
          int cnt = 1;
          idx[t] = 0;
          ord[0] = t;
          lab[t] = {(int8_t)a, (int8_t)b, (int8_t)c, (int8_t)d};
          string s;
          for (int i = 0; i < cnt; i++) {
            int u = ord[i];
            int mk = 0;
            for (int f = 0; f < 6; f++)
              if (T.mark[u] >> EI[lab[u][EV[f][0]]][lab[u][EV[f][1]]] & 1) mk |= 1 << f;
            s.push_back((char)(mk + 1));
            for (int f = 0; f < 4; f++) {
              const G &g = T.g[u][lab[u][f]];
              if (g.t < 0) {
                s.push_back((char)120);
                continue;
              }
              int v = g.t;
              if (idx[v] < 0) {
                idx[v] = cnt;
                ord[cnt++] = v;
                for (int j = 0; j < 4; j++) lab[v][j] = g.p[lab[u][j]];
              }
              int inv[4];
              for (int j = 0; j < 4; j++) inv[lab[v][j]] = j;
              s.push_back((char)(1 + idx[v]));
              int pc = 0;
              for (int j = 0; j < 4; j++) pc = pc * 4 + inv[g.p[lab[u][j]]];
              s.push_back((char)(pc >> 4) + 1);
              s.push_back((char)(pc & 15) + 1);
            }
          }
          if (cnt != T.n) {
            fprintf(stderr, "disconnected\n");
            exit(3);
          }
          if (best.empty() || s < best) best = s;
        }
  return best;
}
// dual lower bound for the deficit. columns: degree five, degree seven, closed circuits of degree six
struct Bd {
  double v;
  vector<double> y;
  vector<array<double, 3>> dev;
};
static long nb = 0, nit = 0;
static double PAT[26][3];
static int PS[26];
static Bd bound(const Tab &T, const Info &I, bool full) {
  nb++;
  int r = 7 - I.marked;
  int m = 2 + I.closed.size();
  vector<int> col(I.c.size(), -1);
  int k5 = I.id[0][0];
  col[k5] = 0;
  for (size_t k = 0; k < I.c.size(); k++)
    if (I.c[k].marked) col[k] = 1;
  for (size_t j = 0; j < I.closed.size(); j++) col[I.closed[j]] = 2 + j;
  int n = T.n;
  vector<array<int, 6>> cc(n);
  for (int t = 0; t < n; t++)
    for (int e = 0; e < 6; e++) cc[t][e] = col[I.id[t][e]];
  vector<double> y(m, 0.0);
  y[0] = 0.08;
  y[1] = -0.05;
  auto eval = [&](const vector<double> &y, vector<double> *g, vector<double> *H,
                  vector<array<double, 3>> *dev) {
    double f = R * (y[0] - y[1]);
    if (g) {
      g->assign(m, 0);
      (*g)[0] = R;
      (*g)[1] = -R;
      H->assign(m * m, 0);
    }
    if (dev) dev->resize(n);
    for (int t = 0; t < n; t++) {
      double w[3] = {0, 0, 0};
      for (int e = 0; e < 6; e++)
        if (cc[t][e] >= 0) w[slot(e)] += y[cc[t][e]];
      KV k = Kf(w);
      f -= k.v;
      if (dev) (*dev)[t] = {k.g[0], k.g[1], k.g[2]};
      if (g) {
        for (int e = 0; e < 6; e++)
          if (cc[t][e] >= 0) {
            int i = slot(e), ci = cc[t][e];
            (*g)[ci] -= k.g[i];
            for (int q = 0; q < 6; q++)
              if (cc[t][q] >= 0) {
                int j = slot(q);
                double h = i == j ? k.c[(i + 1) % 3] + k.c[(i + 2) % 3] : -k.c[3 - i - j];
                (*H)[ci * m + cc[t][q]] += h;
              }
          }
      }
    }
    if (r > 0) {
      double bv = -1;
      int bh = 0;
      KV bk;
      for (int h = 0; h < 26; h++) {
        double w[3] = {y[1] * PAT[h][0], y[1] * PAT[h][1], y[1] * PAT[h][2]};
        KV k = Kf(w);
        if (k.v / PS[h] > bv) {
          bv = k.v / PS[h];
          bh = h;
          bk = k;
        }
      }
      f -= r * bv;
      if (g) {
        double d = 0, hh = 0;
        for (int i = 0; i < 3; i++) {
          d += bk.g[i] * PAT[bh][i];
          for (int j = 0; j < 3; j++)
            hh += PAT[bh][i] * PAT[bh][j] *
                  (i == j ? bk.c[(i + 1) % 3] + bk.c[(i + 2) % 3] : -bk.c[3 - i - j]);
        }
        (*g)[1] -= r * d / PS[bh];
        (*H)[m + 1] += r * hh / PS[bh];
      }
    }
    return f;
  };
  vector<double> g, H;
  double f = 0;
  Bd B;
  for (int it = 0; it < 60; it++) {
    nit++;
    f = eval(y, &g, &H, nullptr);
    if (!full && f > CUT + 1e-6) break;
    double gn = 0;
    for (double x : g) gn = max(gn, fabs(x));
    if (gn < 1e-12) break;
    // solve (H+eps)d=g
    vector<double> A = H, d = g;
    for (int i = 0; i < m; i++) A[i * m + i] += 1e-9;
    bool ok = true;
    for (int i = 0; i < m && ok; i++) {
      for (int j = 0; j <= i; j++) {
        double s = A[i * m + j];
        for (int k = 0; k < j; k++) s -= A[i * m + k] * A[j * m + k];
        if (i == j) {
          if (s <= 1e-14) {
            ok = false;
            break;
          }
          A[i * m + i] = sqrt(s);
        } else A[i * m + j] = s / A[j * m + j];
      }
    }
    if (ok) {
      for (int i = 0; i < m; i++) {
        for (int k = 0; k < i; k++) d[i] -= A[i * m + k] * d[k];
        d[i] /= A[i * m + i];
      }
      for (int i = m - 1; i >= 0; i--) {
        for (int k = i + 1; k < m; k++) d[i] -= A[k * m + i] * d[k];
        d[i] /= A[i * m + i];
      }
    } else
      for (auto &x : d) x *= 0.1;
    double gd = 0;
    for (int i = 0; i < m; i++) gd += g[i] * d[i];
    if (gd < 1e-14) break;
    double a = 1;
    bool mv = false;
    for (int ls = 0; ls < 30; ls++, a /= 2) {
      vector<double> z = y;
      for (int i = 0; i < m; i++) z[i] += a * d[i];
      double fz = eval(z, nullptr, nullptr, nullptr);
      if (fz >= f + 1e-4 * a * gd) {
        y = z;
        mv = true;
        break;
      }
    }
    if (!mv) break;
  }
  // round multipliers to 1e-9 and re-evaluate
  for (auto &x : y) x = round(x * 1e9) / 1e9;
  B.v = eval(y, nullptr, nullptr, &B.dev);
  B.y = y;
  return B;
}
static map<vector<long>, int> leaves;
static double weakest = 1e9;
static void record(const Tab &T, const Info &I, const Bd &B) {
  weakest = min(weakest, B.v);
  if (!LF) return; // write y5,y7,r and sorted nonconstant weight triples (integers 1e-9)
  vector<int> col(I.c.size(), -1);
  col[I.id[0][0]] = 0;
  for (size_t k = 0; k < I.c.size(); k++)
    if (I.c[k].marked) col[k] = 1;
  for (size_t j = 0; j < I.closed.size(); j++) col[I.closed[j]] = 2 + j;
  vector<array<long, 3>> W;
  for (int t = 0; t < T.n; t++) {
    array<long, 3> w = {0, 0, 0};
    for (int e = 0; e < 6; e++) {
      int c = col[I.id[t][e]];
      if (c >= 0) w[slot(e)] += lround(B.y[c] * 1e9);
    }
    sort(w.begin(), w.end());
    long m = w[0];
    for (auto &x : w) x -= m;
    if (w[2]) W.push_back(w);
  }
  sort(W.begin(), W.end());
  vector<long> k = {lround(B.y[0] * 1e9), lround(B.y[1] * 1e9), 7 - I.marked};
  for (auto &w : W) {
    k.push_back(w[1]);
    k.push_back(w[2]);
  }
  leaves[k]++;
}
struct Move {
  int t, f, t2;
  int8_t p[4];
};
static void glue(Tab &T, const Move &m) {
  int8_t inv[4];
  for (int i = 0; i < 4; i++) inv[m.p[i]] = i;
  G &g = T.g[m.t][m.f];
  g.t = m.t2;
  memcpy(g.p, m.p, 4);
  G &h = T.g[m.t2][m.p[m.f]];
  h.t = m.t;
  memcpy(h.p, inv, 4);
}
static void fresh(Tab &T) {
  int t = T.n++;
  if (T.n >= 48) {
    fprintf(stderr, "size\n");
    exit(4);
  }
  for (int f = 0; f < 4; f++) T.g[t][f].t = -1;
  T.mark[t] = 0;
  T.s[t] = 1;
}
static bool quick(const Tab &T, const Info &I, int t, int f, int t2, const int8_t *p) {
  for (int e = 0; e < 6; e++) {
    int a = EV[e][0], b = EV[e][1];
    if (a == f || b == f) continue;
    int e2 = EI[p[a]][p[b]];
    int x = I.id[t][e], y = I.id[t2][e2];
    const Comp &A = I.c[x], &B = I.c[y];
    if ((A.marked > 0) != (B.marked > 0)) return false;
    int k5 = I.id[0][0];
    int lim = (x == k5 || y == k5) ? 5 : (stage5 ? 1000 : A.marked ? 7 : 6);
    if (x != y) {
      if (A.len + B.len > lim) return false;
    } else { // same path: ends must be the two ends
      if (stage5 && lim == 1000) continue;
      if (A.len != lim) { return false; }
    }
  }
  return true;
}
static void moves(const Tab &T, const Info &I, int t, int f, vector<Move> &M) {
  M.clear();
  for (int u = 0; u < T.n; u++)
    for (int h = 0; h < 4; h++) {
      if (T.g[u][h].t >= 0 || (u == t && h == f)) continue;
      int o[3], q = 0;
      for (int v = 0; v < 4; v++)
        if (v != h) o[q++] = v;
      sort(o, o + 3);
      do {
        Move m;
        m.t = t;
        m.f = f;
        m.t2 = u;
        q = 0;
        for (int v = 0; v < 4; v++) m.p[v] = v == f ? h : o[q++];
        if (ORI && parity(m.p) * T.s[t] * T.s[u] != -1) continue;
        if (quick(T, I, t, f, u, m.p)) M.push_back(m);
      } while (next_permutation(o, o + 3));
    }
}
static bool freshok(const Tab &T, const Info &I, int t, int f) {
  for (int e = 0; e < 6; e++) {
    if (EV[e][0] == f || EV[e][1] == f) continue;
    int x = I.id[t][e];
    const Comp &C = I.c[x];
    int lim = x == I.id[0][0] ? 5 : (stage5 ? 1000 : C.marked ? 7 : 6);
    if (C.len + 1 > lim) return false;
    if (C.marked && I.marked + 1 > 7) return false;
  }
  return true;
}
static void children(const Tab &T, const Info &I, int t, int f, vector<Tab> &out) {
  vector<Move> M;
  moves(T, I, t, f, M);
  out.clear();
  Info J;
  for (auto &m : M) {
    Tab U = T;
    glue(U, m);
    if (analyse(U, J)) out.push_back(U);
  }
  if (freshok(T, I, t, f)) {
    Tab U = T;
    fresh(U);
    int k = U.n - 1;
    U.s[k] = -T.s[t];
    Move m;
    m.t = t;
    m.f = f;
    m.t2 = k;
    for (int i = 0; i < 4; i++) m.p[i] = i;
    glue(U, m);
    uint8_t mk = 0;
    int nf[3], q = 0;
    for (int e = 0; e < 6; e++) {
      if (EV[e][0] == f || EV[e][1] == f) {
        nf[q++] = e;
        continue;
      }
      if (T.mark[t] >> e & 1) mk |= 1 << e;
    }
    for (int z = 0; z < (stage5 ? 1 : 8); z++) {
      Tab W = U;
      W.mark[k] = mk;
      for (int i = 0; i < 3; i++)
        if (z >> i & 1) W.mark[k] |= 1 << nf[i];
      if (analyse(W, J)) out.push_back(W);
    }
  }
}
static long calls = 0, ndup = 0, cut = 0, stripc = 0, forced = 0, guards = 0, rej6 = 0, closedT = 0;
static int maxn = 0;
static unordered_set<string> seen;
static vector<pair<Tab, double>> surv;
static set<string> survc;
// two exposed faces joined by paths of lengths 1, 3 and 5, after the edge of degree seven is closed
static bool strip(const Tab &T, const Info &I) {
  if (I.seven < 0) return false;
  int one = 0;
  const Comp *o = nullptr;
  for (auto &C : I.c)
    if (!C.closed && C.len == 1) {
      one++;
      o = &C;
    }
  if (one != 1) return false;
  auto fid = [](const int *e) { return e[0] * 4 + e[1]; };
  int F = fid(o->end[0]), H = fid(o->end[1]);
  if (F == H) return false;
  int got = 0;
  for (auto &C : I.c)
    if (!C.closed) {
      int a = fid(C.end[0]), b = fid(C.end[1]);
      if ((a == F && b == H) || (a == H && b == F)) {
        if (C.len == 1) got |= 1;
        if (C.len == 3) got |= 2;
        if (C.len == 5) got |= 4;
      }
    }
  return got == 7;
}
static void dfs(const Tab &T, int depth) {
  calls++;
  Info I;
  if (!analyse(T, I)) return;
  maxn = max(maxn, T.n);
  string c = code(T, I);
  if (!seen.insert(c).second) {
    ndup++;
    return;
  }
  if (calls % 20000 == 0) {
    fprintf(stderr, "calls %ld seen %zu depth %d n %d cut %ld surv %zu guard %ld\n", calls,
            seen.size(), depth, T.n, cut, surv.size(), guards);
  }
  if (T.n > GUARD) {
    guards++;
    return;
  }
  // a path of full length must close up now, so its ends may not be on one face
  int fp = -1;
  for (size_t k = 0; k < I.c.size(); k++) {
    auto &C = I.c[k];
    if (!C.closed && C.len == (C.marked ? 7 : 6)) {
      if (C.end[0][0] == C.end[1][0] && C.end[0][1] == C.end[1][1]) {
        rej6++;
        return;
      }
      fp = k;
    }
  }
  if (strip(T, I)) {
    stripc++;
    return;
  }
  bool open = false;
  for (int t = 0; t < T.n; t++)
    for (int f = 0; f < 4; f++)
      if (T.g[t][f].t < 0) open = true;
  Bd B = bound(T, I, !open || STRAT != 3);
  if (B.v > CUT + 1e-9) {
    cut++;
    record(T, I, B);
    return;
  }
  if (!open) {
    closedT++;
    if (I.seven < 0) return;
    if (survc.insert(c).second) surv.push_back({T, B.v});
    return;
  }
  vector<Tab> ch, bestc;
  if (fp >= 0) {
    forced++;
    children(T, I, I.c[fp].end[0][0], I.c[fp].end[0][1], ch);
    for (auto &U : ch) dfs(U, depth + 1);
    return;
  }
  // choose a facet
  vector<pair<double, int>> cand;
  bool mo = I.mopen;
  for (size_t k = 0; k < I.c.size(); k++) {
    auto &C = I.c[k];
    if (C.closed || (mo && !C.marked)) continue;
    double s = 0;
    for (int t = 0; t < T.n; t++)
      for (int e = 0; e < 6; e++)
        if (I.id[t][e] == (int)k) s += B.dev[t][slot(e)];
    double sc = (fabs(s) + 1e-6) * pow(2.5, C.len);
    for (int z = 0; z < 2; z++) cand.push_back({-sc, C.end[z][0] * 4 + C.end[z][1]});
  }
  sort(cand.begin(), cand.end());
  if (STRAT == 1) {
    int F = cand[0].second;
    children(T, I, F / 4, F % 4, bestc);
  } else {
    size_t bn = 1e9;
    set<int> done;
    int lim = STRAT == 2 ? 1000 : 8;
    for (auto &p : cand) {
      if (!done.insert(p.second).second) continue;
      if ((int)done.size() > lim) break;
      children(T, I, p.second / 4, p.second % 4, ch);
      if (ch.size() < bn) {
        bn = ch.size();
        bestc = ch;
      }
      if (bn == 0) return;
    }
  }
  for (auto &U : bestc) dfs(U, depth + 1);
}
// all ways to close the edge of degree five
static vector<Tab> stars;
static set<string> starcode;
static long starrec = 0;
static void five(const Tab &T) {
  Info I;
  if (!analyse(T, I)) return;
  const Comp &C = I.c[I.id[0][0]];
  if (C.closed) {
    starrec++;
    if (starcode.insert(code(T, I)).second) stars.push_back(T);
    return;
  }
  vector<Tab> ch;
  children(T, I, C.end[1][0], C.end[1][1], ch);
  for (auto &U : ch) five(U);
}
int main(int ac, char **av) {
  ORI = av[1][0] == 'o';
  CUT = atof(av[2]);
  STRAT = atoi(av[3]);
  GUARD = atoi(av[4]);
  LF = ac > 5 ? fopen(av[5], "w") : nullptr;
  for (int k = 1; k <= 36; k++) {
    long double z = 0;
    for (int n = 200; n >= 1; n--) z += powl((long double)n, -2 * k);
    if (k == 1) z = M_PIl * M_PIl / 6;
    if (k == 2) z = powl(M_PIl, 4) / 90;
    if (k == 3) z = powl(M_PIl, 6) / 945;
    if (k == 4) z = powl(M_PIl, 8) / 9450;
    lc[k] = (double)(z / (k * (2 * k + 1)));
  }
  V3 = 3 * Lob(R);
  int h = 0;
  for (int a = 0; a < 3; a++)
    for (int b = 0; b < 3; b++)
      for (int c = 0; c < 3; c++)
        if (a + b + c) {
          PAT[h][0] = a;
          PAT[h][1] = b;
          PAT[h][2] = c;
          PS[h++] = a + b + c;
        }
  printf("v3 %.16f\n", V3);
  Tab T;
  memset(&T, 0, sizeof T);
  T.n = 0;
  fresh(T);
  // first close the edge of degree five; the lengths of the other paths are not restricted yet
  stage5 = true;
  five(T);
  stage5 = false;
  printf("five-star records %ld classes %zu\n", starrec, stars.size());
  fflush(stdout);
  long assign = 0, cont = 0;
  if (STRAT > 0)
    for (auto &S : stars) {
      stage5 = true;
      Info I;
      analyse(S, I);
      stage5 = false;
      int k5 = I.id[0][0];
      vector<int> cs;
      for (size_t k = 0; k < I.c.size(); k++)
        if ((int)k != k5 && I.c[k].len <= 7) cs.push_back(k);
      vector<int> ch;
      function<void(size_t, int)> rec = [&](size_t i, int tot) {
        if (i == cs.size()) {
          Tab U = S;
          for (int k : ch)
            for (int t = 0; t < U.n; t++)
              for (int e = 0; e < 6; e++)
                if (I.id[t][e] == k) U.mark[t] |= 1 << e;
          Info J;
          if (!analyse(U, J)) return;
          assign++;
          long c0 = cut;
          dfs(U, 0);
          if (cut != c0 + 1) cont++;
          return;
        }
        rec(i + 1, tot);
        if (tot + I.c[cs[i]].len <= 7) {
          ch.push_back(cs[i]);
          rec(i + 1, tot + I.c[cs[i]].len);
          ch.pop_back();
        }
      };
      rec(0, 0);
    }
  printf("mark assignments %ld continuing %ld\n", assign, cont);
  printf("calls %ld distinct %zu dup %ld cut %ld weakest %.12f strip %ld forced %ld six-reject %ld "
         "closed-surviving visits %ld maxn %d GUARD HITS %ld bounds %ld newton %ld\n",
         calls, seen.size(), ndup, cut, weakest, stripc, forced, rej6, closedT, maxn, guards, nb,
         nit);
  printf("SURVIVORS %zu\n", surv.size());
  for (auto &p : surv) {
    const Tab &T = p.first;
    printf("n=%d deficit %.13f |", T.n, p.second);
    for (int t = 0; t < T.n; t++)
      for (int f = 0; f < 4; f++) {
        printf(" %d:%d%d%d%d", T.g[t][f].t, T.g[t][f].p[0], T.g[t][f].p[1], T.g[t][f].p[2],
               T.g[t][f].p[3]);
      }
    printf("\n");
  }
  if (LF) {
    for (auto &k : leaves) {
      for (long x : k.first) fprintf(LF, "%ld ", x);
      fprintf(LF, "\n");
    }
    fclose(LF);
    printf("distinct inequalities %zu\n", leaves.size());
  }
  return 0;
}
