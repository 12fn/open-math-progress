// Interval arithmetic and the functions of the paper, for facts.cpp, pair8.cpp and dual.cpp.
//
// Numbers are long double with a mantissa of at least 64 bits. The four operations and sqrt are correctly rounded (IEEE), and every
// result is widened by the relative amount 2^-63 on each side. exp, log, log1p and sqrt of the C library are widened by 2^-60.
// ASSUMPTION: the relative error of expl, logl, log1pl is below 2^-60, that is, eight units in the last place.
// Do not compile with -ffast-math.
#pragma once
#include <algorithm>
#include <cfloat>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
#ifndef PLANT
#define PLANT 0          // numbers of planted errors, see run.sh; 0 = the program of the paper
#endif
typedef long double R;
static_assert(LDBL_MANT_DIG >= 64, "long double needs a mantissa of 64 bits");
static const R EP = 1.0842021724855044e-19L, TI = 1e-4900L, EF = 8.673617379884035e-19L;   // 2^-63, underflow, 2^-60

struct I { R a, b; I() {} I(R x) : a(x), b(x) {} I(R x, R y) : a(x), b(y) {} };            // [a,b]
static inline R dn(R x) { return x - fabsl(x) * EP - TI; }
static inline R up(R x) { return x + fabsl(x) * EP + TI; }
static inline I operator+(I x, I y) { return I(dn(x.a + y.a), up(x.b + y.b)); }
static inline I operator-(I x, I y) { return I(dn(x.a - y.b), up(x.b - y.a)); }
static inline I operator-(I x) { return I(-x.b, -x.a); }
static inline I operator*(I x, I y) {
    R p = x.a * y.a, q = x.a * y.b, r = x.b * y.a, s = x.b * y.b;
    return I(dn(std::min(std::min(p, q), std::min(r, s))), up(std::max(std::max(p, q), std::max(r, s))));
}
static inline I inv(I y) {
    if (!(y.a > 0 || y.b < 0)) { fprintf(stderr, "division by an interval with zero\n"); exit(3); }
    return I(dn(1 / y.b), up(1 / y.a));
}
static inline I operator/(I x, I y) { return x * inv(y); }
static inline I ex(I x) { R p = expl(x.a), q = expl(x.b); return I(p - p * EF, q + q * EF); }
static inline I lg(I x) {
    if (!(x.a > 0)) { fprintf(stderr, "logarithm of a number that may be <= 0\n"); exit(3); }
    R p = logl(x.a), q = logl(x.b);
    return I(p - fabsl(p) * EF - TI, q + fabsl(q) * EF + TI);
}
static inline I l1p(I x) {
    if (!(x.a > -1)) { fprintf(stderr, "log1p of a number that may be <= -1\n"); exit(3); }
    R p = log1pl(x.a), q = log1pl(x.b);
    return I(p - fabsl(p) * EF - TI, q + fabsl(q) * EF + TI);
}
static inline I sq(I x) {            // square root of a number that is known to be >= 0
    if (x.a < 0) x.a = 0;
    R p = sqrtl(x.a), q = sqrtl(x.b);
    return I(p - p * EF, q + q * EF);
}
static const I PI(3.14159265358979323846L - 3e-19L, 3.14159265358979323846L + 3e-19L);
static const I LN2(0.693147180559945309417L - 1e-19L, 0.693147180559945309417L + 1e-19L);

// The functions at a point p = s^2 (a thin interval). Names in the paper:
//   E = e^(-p/2), mu, nu = -mu', m2 = M_2, m3 = M_3, X = 4 psi(s)^2, a = artanh(sqrt X)/sqrt X, a1 = da/dX,
//   k = pi kappa, mk = -k', g = g(p) = G(s), ps = psi(s) for s >= 0.
struct Pt { I p, E, mu, nu, m2, m3, X, a, a1, k, mk, g, ps; };

static I Mn(int n, I p, I E) {       // M_n = e^(-p/2) sum_j p^j / ((2n+1)(2n+3)...(2n+2j+1)); tail <= last term as soon as the ratio is < 1/2
    I t = I(1) / I(2 * n + 1), s = t;
    for (int j = 1;; j++) {
        t = t * p / I(2 * n + 2 * j + 1);
        s = s + t;
        if (p.b / (2 * n + 2 * j + 3) < 0.5L && t.b < 1e-24L * s.b) { s.b = up(s.b + 2 * t.b); break; }
    }
    return E * s;
}

static Pt pt(I p, bool full = false) {
    Pt z;
    z.p = p;
    z.E = ex(-(p / I(2)));
    z.mu = Mn(0, p, z.E);
    z.nu = Mn(1, p, z.E) / I(2);
    if (full) { z.m2 = Mn(2, p, z.E); z.m3 = Mn(3, p, z.E); }
    z.X = I(2) / PI * p * z.mu * z.mu;
    I x = sq(z.X);
    z.ps = x / I(2);
    if (PLANT == 1) z.ps = z.ps * I(1 + 1e-8L);
    if (z.X.b < 0.02L) {             // power series in X with a geometric tail
        I X = z.X, a(0), d(0), g(0), pw(1);
        for (int j = 0; j < 16; j++) {
            a = a + pw / I(2 * j + 1);
            g = g + pw * X / I((2 * j + 2) * (2 * j + 1));
            d = d + pw * I(j + 1) / I(2 * j + (PLANT == 3 ? 4 : 3));
            pw = pw * X;
        }
        R T = pw.b * 2;
        a.b = up(a.b + T); g.b = up(g.b + T); d.b = up(d.b + T * 20);
        z.a = a; z.a1 = d; z.g = g;
    } else {
        I om;                        // 1 - 2 psi(s) = 2 Phi(-s); for p >= 64 by phi/s (1 - 1/p) <= Phi(-s) <= phi/s
        if (p.a >= 64) { I f = z.E / sq(I(2) * PI) * I(2) / sq(p); om = I((f * (I(1) - I(1) / p)).a, f.b); }
        else om = I(1) - x;
        I lp = l1p(x), lm = lg(om);
        z.a = (lp - lm) / (I(2) * x);
        z.a1 = (I(1) / (om * (I(1) + x)) - z.a) / (I(2) * z.X);
        z.g = ((I(1) + x) * lp + om * lm) / I(2);
    }
    if (PLANT == 2) z.g = z.g * I(1 - 1e-7L);
    z.k = z.mu * z.E * z.a;
    if (PLANT == 4) z.k = z.k * I(1 + 1e-6L);
    z.mk = z.E * z.a * (z.mu / I(2) + z.nu) - z.E * z.E * z.mu * z.mu * z.a1 * (I(2) / PI);
    if (p.a >= 64) z.mk = I(0, z.k.b);   // 0 <= -k' <= k, since -k'/k < 1/2 + 1/(2p)
    return z;
}
