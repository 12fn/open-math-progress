// Finite part, second program: 4y t_n(y) > 3 f_n(y)^2 for 76 <= n < n0(x), with 5 percent more in n and 0.02 more in x. (n <= 75: exact polynomials.)
// By the referee of the notes, who had read the first program. Same recursion, same rule for the next cell with other constants, other rounding: to nearest with a margin.
// All sums have positive terms. With u = 2^-64 the relative error of z_k is at most 6 k^2 u, by induction from j(k-j) >= k-1,
// and that of f_n, t_n at most 16 n^2 u < 3e-11 for n <= 5250. The margin is 1e-9 for each.
// z_k = d(k) s^k y^(-k(k-1)/2) / (k-1)!, s a power of two;  z_k = (1/(k-1)) sum_j z_j z_(k-j) (y^-j - 1): remove vertex 2, component of vertex 1.
#include <algorithm>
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
const L MARGIN = 1e-9L;
static std::vector<L> z, a, w, q, v, f, t;

static void eval(int N, L r) {
    const L y = 1 - r, yi = 1 / y, s = ldexpl(1, (int)lrintl(-log2l(2.718281828L * r)));
    z.assign(N + 2, 0); a = w = q = v = f = t = z;
    L p = 1;
    for (int j = 1; j <= N; j++) { p *= yi; w[j] = w[j - 1] + r * p; }        // y^-j - 1 = r (y^-1 + ... + y^-j)
    a[1] = s;
    for (int m = 1; m < N; m++) a[m + 1] = a[m] * s * (w[m] + 1) / m;
    z[1] = s; v[1] = s * w[1];
    for (int k = 2; k <= N; k++) { L S = 0; for (int j = 1; j < k; j++) S += v[j] * z[k - j]; z[k] = S / (k - 1); v[k] = z[k] * w[k]; }
    for (int n = 2; n <= N; n++) { L S = 0; for (int k = 1; k < n; k++) S += z[k] * a[n - k]; q[n] = S; f[n] = S / ((n - 1) * a[n]); }
    for (int n = 3; n <= N; n++) { L S = 0; for (int k = 1; k <= n - 2; k++) S += z[k] * q[n - k]; t[n] = S / ((L)(n - 1) * (n - 2) * a[n]); }
    for (int n = 3; n <= N; n++) if (!(f[n] > 0 && f[n] < 1.0001L && t[n] > 0 && t[n] < 1.0001L)) { puts("NOT VERIFIED: range error"); exit(1); }
}
static int need(L x) {
    int m = x <= 1.62L ? 5000 : x <= 1.92L ? 3000 : x <= 2.22L ? 1000 : x <= 2.52L ? 500 : x <= 3.02L ? 300 : x <= 3.52L ? 200 : x <= 7.1L ? 120 : 0;
    return m + m / 20;
}

int main() {
    L r = 0.00025L, h = 1e-3L, worst = 9, wr = 0;
    auto top = [&](L r) { int M = 0; L la = -log1pl(-r); for (int n = 76; n < 5250; n++) if (n < need(n * la)) M = n; return M; };
    int N = top(r), wn = 0;
    long cells = 0, halved = 0;
    eval(N, r);
    std::vector<L> F = f;
    bool A = true;
    for (int n = 76; n <= N; n++) A = A && f[n] > 2 - 4 * (1 - r) / 3 + MARGIN;
    printf("start at r = %.6Lf, n <= %d; region A for all 76 <= n <= %d there, and so for all smaller r: %s\n", r, N, N, A ? "yes" : "no");
    if (!A) return 1;
    while (true) {
        int M = top(r);
        if (M == 0) break;                                     // no n >= 76 with x <= 7.1 is left
        L r2 = r * (1 + h), y2 = 1 - r2, la = -log1pl(-r), room = 9;
        eval(M, r2);
        bool ok = true;
        for (int n = 76; n <= M && ok; n++) {
            if (n >= need(n * la) || f[n] * (1 - MARGIN) > 2 - 4 * y2 / 3 + 1e-15L) continue;
            L c = 4 * y2 * t[n] / (3 * F[n] * F[n]) * (1 - 4 * MARGIN);
            if (!(c > 1)) { ok = false; break; }
            if (c - 1 < worst) { worst = c - 1; wn = n; wr = r2; }
            room = std::min(room, (4 * y2 * t[n] / (3 * f[n] * f[n]) - 1) / (5 * n * r2));
        }
        if (!ok) { halved++; h /= 2; if (h < 1e-9L) { puts("NOT VERIFIED"); return 1; } continue; }
        F = f; r = r2; cells++; h = std::min<L>(0.01L, 0.8L * room);
    }
    printf("VERIFIED up to r = %.6Lf, where x > 7.1 for all n >= 76: %ld cells, %ld halved, least ratio - 1 = %.3Le at n = %d, r = %.6Lf\n", r, cells, halved, worst, wn, wr);
}
