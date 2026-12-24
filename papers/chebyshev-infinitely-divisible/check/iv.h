// Interval arithmetic in double precision. Every basic operation is widened outwards by nextafter.
// exp, expm1, sin and cos of the C library are widened by a relative 1e-15 (exp, expm1) or an absolute 3e-15 (sin, cos).
// This assumes that their error is below four units in the last place. Some functions of one variable in the programs (Cg, e0, e1, q, g4, sinc)
// use ordinary doubles at a point and add an allowance for rounding that was estimated by hand.
#pragma once
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
using std::max; using std::min;
// number of a planted error for the tests in run.sh; 0 means none. It is printed, so that it cannot stay unnoticed.
static int plant() { const char *s = getenv("PLANT"); int n = s ? atoi(s) : 0; if (n) printf("PLANTED ERROR %d\n", n); return n; }
static const int PLANT = plant();

struct I { double a, b; I() : a(0), b(0) {} I(double x) : a(x), b(x) {} I(double x, double y) : a(x), b(y) {} };
static inline double dn(double x) { return std::nextafter(x, -INFINITY); }
static inline double up(double x) { return std::nextafter(x, INFINITY); }
static inline I operator+(I x, I y) { return I(dn(x.a + y.a), up(x.b + y.b)); }
static inline I operator-(I x, I y) { return I(dn(x.a - y.b), up(x.b - y.a)); }
static inline I operator-(I x) { return I(-x.b, -x.a); }
static inline I operator*(I x, I y) {
  double p = x.a * y.a, q = x.a * y.b, r = x.b * y.a, s = x.b * y.b;
  return I(dn(min(min(p, q), min(r, s))), up(max(max(p, q), max(r, s))));
}
static inline I operator/(I x, I y) {
  if (y.a <= 0 && y.b >= 0) { puts("division by an interval with 0"); exit(9); }
  double p = x.a / y.a, q = x.a / y.b, r = x.b / y.a, s = x.b / y.b;
  return I(dn(min(min(p, q), min(r, s))), up(max(max(p, q), max(r, s))));
}
static inline I sq(I x) {
  double u = x.a * x.a, v = x.b * x.b;
  if (x.a >= 0) return I(max(0., dn(u)), up(v));
  if (x.b <= 0) return I(max(0., dn(v)), up(u));
  return I(0, up(max(u, v)));
}
static inline I hull(I x, I y) { return I(min(x.a, y.a), max(x.b, y.b)); }
static inline I meet(I x, I y) { return I(max(x.a, y.a), min(x.b, y.b)); }   // both contain the true value
static inline double mid(I x) { return .5 * (x.a + x.b); }
static inline double mag(I x) { return max(std::fabs(x.a), std::fabs(x.b)); }
static inline double wdn(double v) { return v - std::fabs(v) * 1e-15 - 1e-300; }
static inline double wup(double v) { return v + std::fabs(v) * 1e-15 + 1e-300; }
static inline I Exp(I x) { return I(max(0., wdn(std::exp(x.a))), wup(std::exp(x.b))); }
static const I PI(3.141592653589793, 3.1415926535897936), TPI = I(2) * PI;
static inline I Cos(I x) {   // the extreme values are found from the multiples of pi in x (a little widened)
  if (x.b - x.a >= 6.2831) return I(-1, 1);
  double ca = std::cos(x.a), cb = std::cos(x.b), lo = max(-1., min(ca, cb) - 3e-15), hi = min(1., max(ca, cb) + 3e-15);
  double ka = x.a / M_PI, kb = x.b / M_PI;
  for (double k = std::ceil(ka - 1e-12 - 1e-15 * std::fabs(ka)); k <= kb + 1e-12 + 1e-15 * std::fabs(kb); k += 1)
    if (std::fmod(std::fabs(k), 2) == 0) hi = 1; else lo = -1;
  return I(lo, hi);
}
static inline I Sin(I x) { return Cos(x - PI / I(2)); }
static inline I Sqrt(I x) { return I(max(0., dn(std::sqrt(x.a))), up(std::sqrt(x.b))); }

// Gauss-Legendre rule with 20 points on [-1,1]
static double gx[20], gw[20];
[[maybe_unused]] static void gauss() {
  const int n = 20;
  for (int i = 0; i < n; i++) {
    long double x = cosl(M_PIl * (i + .75L) / (n + .5L)), p1, p2, d = 1;
    for (int it = 0; it < 60; it++) {
      p1 = 1; p2 = 0;
      for (int j = 0; j < n; j++) { long double p3 = p2; p2 = p1; p1 = ((2 * j + 1) * x * p2 - j * p3) / (j + 1); }
      d = n * (x * p1 - p2) / (x * x - 1); x -= p1 / d;
    }
    gx[i] = x; gw[i] = 2 / ((1 - x * x) * d * d);
  }
}
static inline I node(double a, double b, int i) { double z = (a + b) / 2 + (b - a) / 2 * gx[i]; return I(dn(dn(z)), up(up(z))); }
static inline I weight2(double a, double b, int i) { return I((b - a) * gw[i]) * I(1 - 1e-15, 1 + 1e-15); }   // twice the weight on [a,b]
