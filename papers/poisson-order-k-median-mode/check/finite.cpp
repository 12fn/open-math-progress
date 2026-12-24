// First program for the finite part.  finite D k0 k1 | finite M k0 k1 | finite T D|M k0 k1
// For lambda = n/kappa it computes h_j = p_j/p_0 for j = 0..n from  j h_j = lambda * sum_{i=1..k} i h_{j-i}.
// ONLY additions, multiplications and divisions of positive numbers are used. No difference is formed, so no digits cancel.
// Each h_i goes through at most k+7 roundings on its way into h_j. So h_j has a relative error below
//   EPS = 2 (k+20) (n+5) 2^-64,   which also covers the sums and the exponential function in mode D.
// Values with an index above n are smaller than the maximum of the k values before them, because the mean is n.
// D: median = n - floor((k+4)/8) for kappa <= n <= (1+18/k) kappa.
// M: for 2 kappa <= n <= (2+64/k) kappa, with m = n - floor((3k+5)/8):
//    (a) h increases strictly on 0..m, (b) h decreases strictly on m..n, (c) h_j > h_(j-k) for m < j <= n.
//    So m is the only mode. All neighbouring values are compared as quotients.
// T: the largest n below kappa (D) or 2 kappa (M) for which the formula fails or is not certified, or 0.
// A comparison counts only if the relative gap is more than 1000 EPS (10 EPS in mode T).
#ifdef __FAST_MATH__
#error "do not use -ffast-math"
#endif
#include <algorithm>
#include <cfloat>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
static_assert(LDBL_MANT_DIG >= 64, "needs long double with a mantissa of at least 64 bits");
typedef long double ld;

static void weights(int k, long n, ld lam, std::vector<ld> &h) {
    std::vector<ld> U(k + 1, 0), V(k + 1, 0);   // sums over the last r values of the previous block: weighted, and plain
    h[0] = 1;
    ld P = 1, Q = 1;                            // the same for the current block
    long B = 0;
    for (long j = 1; j <= n; j++) {
        long s = j - B;
        ld S = Q + (U[k - s] + s * V[k - s]);
        h[j] = lam * S / j;
        if (s < k) { P += h[j]; Q += P; continue; }
        ld u = 0, w = 0;
        for (int t = 1; t <= k; t++) { u += t * h[j - t]; w += h[j - t]; U[t] = u; V[t] = w; }
        B = j; P = Q = h[j];
    }
}

static ld median_gap(int k, long n, ld lam, const std::vector<ld> &h) {
    long m = n - (k + 4) / 8;
    if (m < 0) return -1;
    ld a = 0, half = expl(k * lam) / 2;
    for (long j = 0; j < m; j++) a += h[j];
    return std::min(1 - a / half, (a + h[m]) / half - 1);
}

static ld shape_gap(int k, long n, const std::vector<ld> &h) {
    long m = n - (3 * k + 5) / 8;
    ld q = 0;                                    // the largest quotient; all must be below 1
    for (long j = 0; j < m; j++) q = std::max(q, h[j] / h[j + 1]);
    for (long j = m; j < n; j++) q = std::max(q, h[j + 1] / h[j]);
    for (long j = m + 1; j <= n; j++) q = std::max(q, h[j - k] / h[j]);
    return 1 - q;
}

static ld mode_gap(int k, long n, const std::vector<ld> &h) {
    long m = n - (3 * k + 5) / 8;
    if (m < 0) return -1;
    ld o = 0;
    for (long j = 0; j <= n; j++) if (j != m) o = std::max(o, h[j]);
    return 1 - o / h[m];
}

int main(int argc, char **argv) {
    bool T = argc == 5 && !strcmp(argv[1], "T");
    if (!T && argc != 4) return 2;
    char what = argv[T ? 2 : 1][0];
    if (what != 'D' && what != 'M') return 2;
    int k0 = atoi(argv[argc - 2]), k1 = atoi(argv[argc - 1]);
    if (k0 < 2 || k1 < k0) return 2;
    long cases = 0;
    ld smallest = 1, worst = 0;
    for (int k = k0; k <= k1; k++) {
        long kap = (long)k * (k + 1) / 2, lo = what == 'D' ? kap : 2 * kap, hi = lo + (what == 'D' ? 9L : 32L) * (k + 1);
        std::vector<ld> h((T ? lo : hi) + 1);
        if (T) {
            long n = lo - 1;
            for (; n > 0; n--) {
                weights(k, n, (ld)n / kap, h);
                ld gap = what == 'D' ? median_gap(k, n, (ld)n / kap, h) : mode_gap(k, n, h);
                if (!(gap > 10 * 2.0L * (k + 20) * (n + 5) * powl(2, -64))) break;
            }
            printf("%d %ld %.4Lf\n", k, n, (ld)n / kap);
            continue;
        }
        for (long n = lo; n <= hi; n++) {
            ld lam = (ld)n / kap, eps = 2.0L * (k + 20) * (n + 5) * powl(2, -64);
            weights(k, n, lam, h);
            ld gap = what == 'D' ? median_gap(k, n, lam, h) : shape_gap(k, n, h);
            if (!(gap > 1000 * eps)) { printf("FAILURE at k=%d n=%ld gap=%Lg\n", k, n, gap); return 1; }
            cases++;
            smallest = std::min(smallest, gap);
            worst = std::max(worst, eps);
        }
    }
    if (!T) printf("%s k=%d..%d: %ld cases, no failure, smallest relative gap %.3Le, largest error bound %.2Le\n", what == 'D' ? "median" : "mode and shape", k0, k1, cases, smallest, worst);
    return 0;
}
