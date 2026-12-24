// Finite part, first program: 4y t_n(y) > 3 f_n(y)^2 for 11 <= n < n0(x), x = -n ln y, with rounding down and up (x87, 64-bit mantissa).
// t_n and f_n increase with y. So on a cell [y1,y2] it is enough that 4 y1 t_n(y1) > 3 f_n(y2)^2, or that f_n(y1) > 2 - 4 y1/3 (region A).
// r = 1-y = p/2 runs upwards.
//   Z_k = d(k) L^k / ((k-1)! y^(k(k-1)/2)),  A_m = L^m / ((m-1)! y^(m(m-1)/2)),  L a power of two (scaling)
//   Z_k = (1/(k-1)) sum_j Z_j Z_(k-j) (y^-j - 1),  f_n = sum_k Z_k A_(n-k) / ((n-1) A_n),  t_n = sum_k Z_k Q_(n-k) / ((n-1)(n-2) A_n),  Q = Z*A.
// All operations are on positive numbers, so rounding every one of them down (up) gives a lower (upper) bound.
#include <algorithm>
#include <cfenv>
#include <cfloat>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
#ifdef __FAST_MATH__
#error "do not compile with -ffast-math"
#endif
static_assert(LDBL_MANT_DIG == 64, "needs a long double with a 64-bit mantissa");
typedef long double L;

struct Pass { std::vector<L> Z, A, Q, R; };

static void run(Pass &P, int N, L r, int mode) {
    const int e = (int)lrintl(-log2l(2.718281828L * r));
    fesetround(mode);
    volatile L y = 1.0L - r;                                   // exact, see quantize
    volatile L yi = 1.0L / y, c = r / y;
    const L lam = ldexpl(1.0L, e);
    P.Z.assign(N + 1, 0); P.A = P.Q = P.R = P.Z;
    std::vector<L> w(N + 1, 0), V(N + 1, 0), &Z = P.Z, &A = P.A, &Q = P.Q, &R = P.R;
    for (int j = 1; j <= N; j++) w[j] = w[j - 1] * yi + c;     // y^-j - 1
    A[1] = lam;
    L pw = 1;
    for (int m = 1; m < N; m++) { pw = pw * yi; A[m + 1] = A[m] * lam * pw / (L)m; }
    Z[1] = lam; V[1] = Z[1] * w[1];
    for (int k = 2; k <= N; k++) { L s = 0; for (int j = 1; j < k; j++) s += V[j] * Z[k - j]; Z[k] = s / (L)(k - 1); V[k] = Z[k] * w[k]; }
    for (int n = 2; n <= N; n++) { L s = 0; for (int k = 1; k < n; k++) s += Z[k] * A[n - k]; Q[n] = s; }
    for (int n = 3; n <= N; n++) { L s = 0; for (int k = 1; k <= n - 2; k++) s += Z[k] * Q[n - k]; R[n] = s; }
    fesetround(FE_TONEAREST);
}
static L quantize(L r) { return ldexpl(floorl(ldexpl(r, 50)), -50); }   // so that 1-r is exact

// The table of the paper: for x in [a,b] all n >= n0 are proved otherwise. Here n < n0 is needed. The ends are widened by 1e-6.
struct Row { double a, b; int n0; };
static const Row rows[] = {{0, 1.44, 3000}, {1.44, 1.6, 5000}, {1.6, 1.9, 3000}, {1.9, 2.2, 1000}, {2.2, 2.5, 500}, {2.5, 3, 300}, {3, 3.5, 200}, {3.5, 7, 120}, {7, 8.5, 76}};
static int n0(L xa, L xb) { int m = 0; for (auto &q : rows) if (xb >= q.a - 1e-6 && xa <= q.b + 1e-6) m = std::max(m, q.n0); return m; }
static int n0after(L x) { int m = 0; for (auto &q : rows) if (x <= q.b + 1e-6) m = std::max(m, q.n0); return m; }   // the largest n0 at x or later

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    L r = quantize(strtold(argv[1], 0)), rend = quantize(strtold(argv[2], 0));
    auto largest = [&](L r) { int N = 0; L la = -log1pl(-r); for (int n = 11; n < 5000; n++) if (n < n0after(n * la)) N = n; return N; };
    const L G = 1e-17L, tiny = 1e-15L;
    Pass lo, hi;
    auto fhi = [&](int n) { return hi.Q[n] / ((n - 1) * lo.A[n]) * (1 + G); };
    auto flo = [&](int n) { return lo.Q[n] / ((n - 1) * hi.A[n]) * (1 - G); };
    auto tlo = [&](int n) { return lo.R[n] / ((L)(n - 1) * (n - 2) * hi.A[n]) * (1 - G); };
    int N = largest(r);
    run(lo, N, r, FE_DOWNWARD); run(hi, N, r, FE_UPWARD);
    std::vector<L> F(N + 1, 0);                                // upper bounds for f_n at the left end of the cell
    bool start = true;
    for (int n = 11; n <= N; n++) { F[n] = fhi(n); if (!(flo(n) >= 2 - 4 * (1 - r) / 3 + tiny)) start = false; }
    printf("start at r = %.6Lf, n <= %d; region A for all 11 <= n <= %d there, and so for all smaller r: %s\n", r, N, N, start ? "yes" : "no");
    if (!start) return 1;
    L h = 1e-3L, worst = 9, wr = 0;
    long cells = 0, halved = 0;
    int wn = 0;
    while (r < rend) {
        L r2 = std::min(rend, quantize(r * (1 + h)));
        if (r2 <= r) { puts("NOT VERIFIED: stuck"); return 1; }
        L y2 = 1 - r2, la = -log1pl(-r), lb = -log1pl(-r2), room = 9;
        int M = largest(r);
        if (M == 0) break;
        if (M > N) { puts("NOT VERIFIED: range grew"); return 1; }
        run(lo, M, r2, FE_DOWNWARD); run(hi, M, r2, FE_UPWARD);
        bool ok = true;
        for (int n = 11; n <= M && ok; n++) {
            if (n >= n0(n * la, n * lb)) continue;
            if (flo(n) >= 2 - 4 * y2 / 3 + tiny) continue;
            L q = 4 * y2 * tlo(n) / (3 * F[n] * F[n]);
            if (!(q > 1 + tiny)) { ok = false; break; }
            if (q - 1 < worst) { worst = q - 1; wn = n; wr = r2; }
            L f = fhi(n);
            room = std::min(room, (4 * y2 * tlo(n) / (3 * f * f) - 1) / (4.6L * n * lb));
        }
        if (!ok) { halved++; h /= 2; continue; }
        r = r2; N = M; cells++;
        for (int n = 11; n <= N; n++) F[n] = fhi(n);
        h = std::min<L>(0.01L, 0.85L * room);
    }
    if (r < rend && largest(r) != 0) { puts("NOT VERIFIED"); return 1; }
    printf("VERIFIED up to r = %.6Lf: %ld cells, %ld halved, least ratio - 1 = %.3Le at n = %d, r = %.6Lf\n", r, cells, halved, worst, wn, wr);
}
