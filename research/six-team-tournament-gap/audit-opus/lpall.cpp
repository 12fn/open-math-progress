// Audit LP: for EVERY orbit word w solve   val(w) = min w.D  s.t. v.D >= 1 (all 42,120 library v),
// triangle inequalities, D >= 0, by dual column generation with full Dantzig pricing (floating point).
// 1/val(w) is the largest X*/(w.D) over all metrics. No use of the author's certificates.
// Args: orbitfile libraryfile. Output per orbit: word val D(15, scaled).
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstring>
#include <string>
#include <vector>
#include <thread>
#include <fstream>
using namespace std;
static int E[6][6]; static vector<vector<float>> S; static int N;
struct Res { double val; double D[15]; int piv; };
static Res solve(const string& s) {
  static const double pert[15] = {1.13,2.71,1.94,2.23,1.41,2.05,1.77,2.89,1.29,1.61,2.47,2.33,1.09,1.83,2.62};
  double B[15][16], pr[15]; int bas[15]; double w[15];
  for (int e = 0; e < 15; e++) w[e] = s[e] - '0';
  for (int i = 0; i < 15; i++) { for (int j = 0; j < 15; j++) B[i][j] = i == j; B[i][15] = w[i] + 1e-6 * pert[i]; bas[i] = i; }
  vector<float> red(N); Res r{};
  for (r.piv = 0; r.piv < 5000; r.piv++) {
    for (int j = 0; j < 15; j++) { pr[j] = 0; for (int i = 0; i < 15; i++) if (bas[i] >= 75) pr[j] += B[i][j]; }
    float* q = red.data(); for (int k = 0; k < N; k++) q[k] = k >= 75 ? 1.f : 0.f;
    for (int e = 0; e < 15; e++) { float p = pr[e]; const float* c = S[e].data(); for (int k = 0; k < N; k++) q[k] -= p * c[k]; }
    float mx = 0; for (int k = 0; k < N; k++) mx = q[k] > mx ? q[k] : mx;
    if (mx < 2e-6f) break;
    int in = 0; while (q[in] != mx) in++;
    double c = in >= 75, dx[15]; for (int e = 0; e < 15; e++) c -= pr[e] * S[e][in];
    if (c < 1e-9) break;
    int out = -1; double lim = 1e300;
    for (int i = 0; i < 15; i++) { dx[i] = 0; for (int e = 0; e < 15; e++) dx[i] += B[i][e] * S[e][in];
      if (dx[i] > 1e-9 && B[i][15] / dx[i] < lim) lim = B[i][15] / dx[i], out = i; }
    if (out < 0) { fprintf(stderr, "unbounded %s\n", s.c_str()); exit(1); }
    for (double& x : B[out]) x /= dx[out];
    for (int i = 0; i < 15; i++) if (i != out) for (int j = 0; j < 16; j++) B[i][j] -= dx[i] * B[out][j];
    bas[out] = in;
  }
  r.val = 0; for (int e = 0; e < 15; e++) r.val += pr[e] * w[e], r.D[e] = pr[e];
  return r;
}
int main(int, char** a) {
  int e = 0; for (int i = 0; i < 6; i++) for (int j = i + 1; j < 6; j++) E[i][j] = E[j][i] = e++;
  vector<vector<int>> c; for (int i = 0; i < 15; i++) { vector<int> v(15); v[i] = 1; c.push_back(v); }
  for (int i = 0; i < 6; i++) for (int j = i + 1; j < 6; j++) for (int k = 0; k < 6; k++) if (k != i && k != j) {
    vector<int> v(15); v[E[i][j]] = -1; v[E[i][k]] = v[E[k][j]] = 1; c.push_back(v); }
  { ifstream f(a[2]); string s; while (f >> s) { vector<int> v; for (char x : s) v.push_back(x - '0'); c.push_back(v); } }
  N = c.size(); S.assign(15, vector<float>(N)); for (int k = 0; k < N; k++) for (int j = 0; j < 15; j++) S[j][k] = c[k][j];
  fprintf(stderr, "columns %d\n", N);
  vector<string> W; { ifstream f(a[1]); string s, n; while (f >> s >> n) W.push_back(s); }
  vector<Res> R(W.size()); vector<thread> t;
  for (int q = 0; q < 4; q++) t.emplace_back([&, q] { for (size_t i = q; i < W.size(); i += 4) R[i] = solve(W[i]); });
  for (auto& x : t) x.join();
  for (size_t i = 0; i < W.size(); i++) { printf("%s %.9f %d", W[i].c_str(), R[i].val, R[i].piv); for (double d : R[i].D) printf(" %.6f", d); puts(""); }
}
