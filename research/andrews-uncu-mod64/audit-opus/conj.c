/* Audit step 2: numerical test of Conjectures 6.1-6.3 with own code.
 * A(t) = [x^t] prod (1+x^s)^2 mod 2^32, t <= NMAX, via
 *   A(x) * phi(-x) = E(x^2),  phi(-x) = 1 + 2 sum_{i>=1} (-1)^i x^{i^2},
 *   E(y) = sum_l (-1)^l y^{l(3l-1)/2}.
 * (A = (f2/f1)^2, phi(-x) = f1^2/f2, product = f2.)  Cross-checked against direct
 * product DP for t <= 4000 in defs.py output (prefix dumped to stdout here).
 * EO_u(2t) = A(t); conjecture arguments are all even.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static uint32_t *A;
static long NMAX;

static long EOu_idx(long N) { /* returns t with N = 2t, or -1 */
    if (N % 2) return -2;
    return N / 2;
}

int main(int argc, char **argv) {
    NMAX = argc > 1 ? atol(argv[1]) : 4000000L;
    A = calloc(NMAX + 1, sizeof(uint32_t));
    int8_t *E = calloc(NMAX + 1, 1);
    for (long l = -100000; l <= 100000; l++) {
        long e = l * (3 * l - 1); /* exponent of x in E(x^2) */
        if (e >= 0 && e <= NMAX) E[e] = (l % 2) ? -1 : 1;
    }
    for (long t = 0; t <= NMAX; t++) {
        uint32_t v = (uint32_t)(int32_t)E[t];
        for (long i = 1; i * i <= t; i++) {
            uint32_t x = 2u * A[t - i * i];
            if (i % 2) v += x; else v -= x; /* move -2(-1)^i A to RHS */
        }
        A[t] = v;
    }
    /* dump prefix for cross-check */
    FILE *f = fopen("A_prefix.txt", "w");
    for (long t = 0; t <= 4000; t++) fprintf(f, "%ld %u\n", t, A[t]);
    fclose(f);

    long primes[] = {7, 11, 19, 23, 31, 43};
    /* controls: p = 1 mod 4 */
    long ctrl[] = {5, 13, 17, 29};
    long total = 0, fails = 0;
    for (int pi = 0; pi < 10; pi++) {
        long p = pi < 6 ? primes[pi] : ctrl[pi - 6];
        int is_ctrl = pi >= 6;
        uint32_t lam = (uint32_t)(p * p + 3 * p + 3);
        for (int k = 0; k <= 1; k++) {
            long p2k = 1; for (int i = 0; i < 2 * k; i++) p2k *= p;
            long p2k1 = p2k * p, p2k2 = p2k1 * p;
            /* 6.2 */
            long c62 = 0, f62 = 0;
            for (long r = 1; r <= p - 1; r++)
                for (long n = 0;; n++) {
                    long Narg = 2 * p2k2 * n + 2 * p2k1 * r + (p2k2 - 1) / 6;
                    long t = EOu_idx(Narg);
                    if (t < 0 || t > NMAX) break;
                    c62++;
                    if (A[t] % 64) f62++;
                }
            /* 6.3: EO_u(2p^{2k} n + (p^{2k}-1)/6) == lam^k EO_u(2n) */
            long c63 = 0, f63 = 0;
            if (k >= 1) {
                uint32_t lk = 1; for (int i = 0; i < k; i++) lk *= lam;
                for (long n = 0;; n++) {
                    long Narg = 2 * p2k * n + (p2k - 1) / 6;
                    long t = EOu_idx(Narg);
                    if (t < 0 || t > NMAX) break;
                    c63++;
                    if ((A[t] - lk * A[n]) % 64) f63++;
                }
            }
            /* also k=2 for 6.3 where in range */
            long c63b = 0, f63b = 0;
            if (k == 1) {
                long p4 = p2k * p * p;
                uint32_t l2 = lam * lam;
                for (long n = 0;; n++) {
                    long Narg = 2 * p4 * n + (p4 - 1) / 6;
                    long t = EOu_idx(Narg);
                    if (t < 0 || t > NMAX) break;
                    c63b++;
                    if ((A[t] - l2 * A[n]) % 64) f63b++;
                }
            }
            printf("%s p=%ld k=%d: 6.2 tested %ld fails %ld | 6.3(k=%d) tested %ld fails %ld",
                   is_ctrl ? "CONTROL" : "", p, k, c62, f62, k, c63, f63);
            if (k == 1) printf(" | 6.3(k=2) tested %ld fails %ld", c63b, f63b);
            printf("\n");
            if (!is_ctrl) { total += c62 + c63 + c63b; fails += f62 + f63 + f63b; }
        }
    }
    /* 6.1 mod 16, p=11, k=0,1 (subsumed by 6.2 p=11 but test literally) */
    long c61 = 0, f61 = 0;
    for (int k = 0; k <= 1; k++) {
        long p2k1 = 11; for (int i = 0; i < 2 * k; i++) p2k1 *= 11;
        long p2k2 = p2k1 * 11;
        for (long r = 1; r <= 10; r++)
            for (long n = 0;; n++) {
                long Narg = 2 * p2k2 * n + 2 * p2k1 * r + (p2k2 - 1) / 6;
                long t = EOu_idx(Narg);
                if (t < 0 || t > NMAX) break;
                c61++;
                if (A[t] % 16) f61++;
            }
    }
    printf("6.1 (p=11,k=0,1, mod 16): tested %ld fails %ld\n", c61, f61);
    printf("TOTAL (non-control 6.2/6.3): tested %ld fails %ld\n", total, fails);
    /* sharpness: is 6.2 true mod 128 for p=7,k=0? */
    long c128 = 0, f128 = 0;
    for (long r = 1; r <= 6; r++)
        for (long n = 0; n < 2000; n++) {
            long t = (2 * 49 * n + 14 * r + 8) / 2;
            c128++; if (A[t] % 128) f128++;
        }
    printf("sharpness p=7 k=0 mod 128: tested %ld nonzero mod 128: %ld\n", c128, f128);
    return 0;
}
