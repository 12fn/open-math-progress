// Second program for the finite part, from the referee's program and tidied.  finite D k0 k1 | finite M k0 k1
// The same statements (a), (b), (c) and the median as in ../finite.cpp, again with operations on positive numbers only.
// Differences: the window sums are built block by block from cumulative sums that are recomputed at the start of each block,
// the three facts are checked separately as differences of quotients, and exp(k lambda) comes from its series with positive terms.
#ifdef __FAST_MATH__
#error "do not use -ffast-math"
#endif
#include <cfloat>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
static_assert(LDBL_MANT_DIG >= 64, "needs long double with a mantissa of at least 64 bits");
typedef long double R;

int main(int c, char **v) {
    if (c != 4 || (v[1][0] != 'D' && v[1][0] != 'M')) return 2;
    bool median = v[1][0] == 'D';
    int k0 = atoi(v[2]), k1 = atoi(v[3]);
    if (k0 < 2 || k1 < k0) return 2;
    long count = 0, fail = 0;
    R least = 9;
    for (int k = k0; k <= k1; k++) {
        long kap = (long)k * (k + 1) / 2, lo = median ? kap : 2 * kap, hi = median ? lo + 9L * (k + 1) : lo + 32L * (k + 1);
        std::vector<R> h(hi + 2 * k + 2), A(k + 1), W(k + 1);
        for (long n = lo; n <= hi; n++) {
            R lam = (R)n / kap;
            for (long b = 0; b <= n; b += k) {      // the block b..b+k-1 from the block before it
                R u = 0, w = 0;
                A[0] = W[0] = 0;
                for (int r = 1; r <= k; r++) { R x = b - r >= 0 ? h[b - r] : 0; u += x; w += r * x; A[r] = u; W[r] = w; }
                R P = 0, Q = 0;
                for (int s = 0; s < k && b + s <= n; s++) {
                    long j = b + s;
                    if (j == 0) { h[0] = P = Q = 1; continue; }
                    h[j] = lam * ((W[k - s] + s * A[k - s]) + Q) / j;
                    P += h[j];
                    Q += P;
                }
            }
            R tol = 1000 * 2 * (R)(k + 20) * (n + 5) * powl(2, -64);
            count++;
            bool good = true;
            if (median) {
                long m = n - (k + 4) / 8;
                R x = k * lam, term = 1, e = 1, a = 0;
                for (int i = 1; i <= 400; i++) { term = term * x / i; e += term; }
                for (long j = 0; j < m; j++) a += h[j];
                R g1 = e / (2 * a) - 1, g2 = 2 * (a + h[m]) / e - 1;
                good = g1 > tol && g2 > tol;
                least = fminl(least, fminl(g1, g2));
            } else {
                long m = n - (3 * k + 5) / 8;
                bool fa = true, fb = true, fc = true;
                for (long j = 0; j < m; j++) { R g = h[j + 1] / h[j] - 1; least = fminl(least, g); fa &= g > tol; }
                for (long j = m; j < n; j++) { R g = 1 - h[j + 1] / h[j]; least = fminl(least, g); fb &= g > tol; }
                for (long j = m + 1; j <= n; j++) { R g = h[j] / h[j - k] - 1; least = fminl(least, g); fc &= g > tol; }
                good = fa && fb && fc;
            }
            if (!good) { fail++; if (fail < 20) printf("FAILURE at k=%d n=%ld\n", k, n); }
        }
    }
    if (fail) return 1;
    printf("%s k=%d..%d: %ld cases, no failure, smallest gap %.3Lg\n", median ? "median" : "mode and shape", k0, k1, count, least);
}
