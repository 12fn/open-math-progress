// 0 < lam <= 3: the test function h satisfies h <= 1 on (-1,1) and h <= 0 for |x| >= 1. Lemma 3 of the paper.
//   testfn 1        only lam <= 1
//   testfn          all of (0,3]
//   testfn values   enclosures at sample points, for check.py
// Boxes in (lam,x): (1-h)/x^2 > 0 for 0 <= x <= 1, and 1 + (A-1)x^2 - pi^2 x^2 (x^2-1)(K1 q_1 + K4 q_4) > 0 for 1 <= x <= 8.
// x >= 8 by q_m(x) = 2 C(2m,m) 4^(-m) sinc(2x)/prod_{i<=m}(1 - 4x^2/i^2).
#include "iv.h"
#include <cstring>
struct Cell { double l0, l1, x0, a1, b1, a4, b4; int n; };
static const Cell cells[] = {
#include "cells.h"
};
static I bessel(double lam) {
  I L(lam), q = sq(L) / I(4), N(0), D(0), t(1);
  for (int k = 0; k < 60; k++) { N = N + t; D = D + t / I(k + 1); t = t * q / I((k + 1.) * (k + 1.)); }
  N.b *= 1 + 1e-14; D.b *= 1 + 1e-14; return I(2) * (I(2) * N / D - L);
}
static double sinc(double x) { return std::fabs(x) < 1e-8 ? 1 : std::sin(M_PI * x) / (M_PI * x); }
// q_m(x) = 2 * 4^(-m) sum_{|j|<=m} C(2m,m+j) sinc(2x+j); |q_m'| <= 1.87
static I q(int m, I x) {
  static const double B1[] = {2, 1}, B4[] = {70, 56, 28, 8, 1}; const double *B = m == 1 ? B1 : B4;
  double c = mid(x), s = B[0] * sinc(2 * c), r = 1.88 * .5 * (x.b - x.a) * 1.000001 + 4e-14;
  for (int j = 1; j <= m; j++) s += B[j] * (sinc(2 * c + j) + sinc(2 * c - j));
  s *= 2 * std::pow(4., -m); return I(s - r, s + r);
}
static double g4(double z) {   // (z^2/2 - 1 + cos z)/z^4, decreasing on [0,4]
  if (z >= 1) return (z * z / 2 - 1 + std::cos(z)) / (z * z * z * z);
  double t = 1. / 24, s = 0; for (int k = 0; k < 12; k++) { s += t; t *= -z * z / ((2 * k + 5.) * (2 * k + 6.)); } return s;
}
static I A, K1, K4; static long boxes; static double minIn, minOut;
static I S(I x) { return K1 * q(1, x) + K4 * q(4, x); }
static I insideValue(I x) {      // (1-h)/x^2 if x <= .6, otherwise 1-h
  if (x.b <= .6) {   // (1-h)/x^2 = 8 pi^2 g4(2 pi x) - sinc^2 (A/(1-x^2) + pi^2 S)
    I T = I(8) * sq(PI) * I(g4(2 * M_PI * x.b) - 1e-14, g4(2 * M_PI * x.a) + 1e-14), sc(sinc(x.b) * (1 - 1e-15), min(1., sinc(x.a) * (1 + 1e-15)));
    return T - sq(sc) * (A / (I(1) - sq(x)) + sq(PI) * S(x));
  }                  // h with d = 1-x
  I d = I(1) - x; d.a = max(0., d.a); I s2 = sq(I(sinc(d.b) * (1 - 1e-15), d.a > 0 ? min(1., sinc(d.a) * (1 + 1e-15)) : 1));
  return I(1) - (d * s2 * (I(1) + (A - I(1)) * sq(x)) / (sq(x) * (I(1) + x)) + sq(PI * d) * s2 * S(x));
}
static I outsideValue(I x) {     // -h pi^2 x^2 (x^2-1)/sin^2(pi x)
  return I(1) + (A - I(1)) * sq(x) - sq(PI) * sq(x) * (sq(x) - I(1)) * S(x);
}
static bool positive(I x, bool in, int depth) {
  boxes++; double g = (in ? insideValue(x) : outsideValue(x)).a, &least = in ? minIn : minOut;
  if (g > 0) { least = min(least, g); return true; }
  if (depth > 30) return false;
  double m = mid(x); return positive(I(x.a, m), in, depth + 1) && positive(I(m, x.b), in, depth + 1);
}
static void setup(const Cell &c, double a, double b) {
  I L(a, b); A = I(bessel(b).a, bessel(a).b); K1 = I(c.a1) + I(c.b1) * L; K4 = I(c.a4) + I(c.b4) * L;   // A decreases in lam
  if (PLANT == 1) K4 = K4 * I(1.05);
  if (PLANT == 2) A = A - I(.02);
}
int main(int argc, char **argv) {
  if (argc > 1 && !strcmp(argv[1], "values")) {
    for (const Cell &c : cells) for (double x : {.05, .3, .59, .61, .85, .97, 1.03, 1.4, 2.7, 6.3}) {
      double l = .5 * (c.l0 + c.l1); setup(c, l, l); I v = x < 1 ? insideValue(I(x)) : outsideValue(I(x)); printf("%.17g %.17g %.17g %.17g\n", l, x, v.a, v.b);
    }
    return 0;
  }
  double top = argc > 1 ? atof(argv[1]) : 3; bool all = true;
  double t4 = 2 * 70. / 256 / (2 * M_PI * 8) * 4096; for (int i = 1; i <= 4; i++) t4 /= 256. / i / i - 1;   // x^4 |q_4| <= t4 for x >= 8
  t4 *= 1.0001;
  for (const Cell &c : cells) {
    if (c.l1 > top) break;
    double w = c.l1 < .25 ? .0004 : .002; int n = (int)std::ceil((c.l1 - c.l0) / w - 1e-9); bool ok = true; boxes = 0; minIn = minOut = 9;
    for (int i = 0; i < n && ok; i++) {
      double a = i == 0 ? c.l0 : c.l0 + (c.l1 - c.l0) * i / n, b = i == n - 1 ? c.l1 : c.l0 + (c.l1 - c.l0) * (i + 1) / n; setup(c, a, b);
      for (int j = 0; j < 20 && ok; j++) ok = positive(I(j / 20., (j + 1) / 20.), true, 0);
      for (int j = 0; j < 70 && ok; j++) ok = positive(I(1 + j / 10., 1 + (j + 1) / 10.), false, 0);
      // x >= 8: x^4 |q_1| <= x/(8 pi) (1 + 1/255), and pi^2/(8 pi) (1 + 1/255) < .3943
      ok = ok && 1 - M_PI * M_PI * mag(K4) * t4 > .5 && (A.a - 1) * 8 > mag(K1) * .3943 * 1.01;
      if (!ok) printf("fails near lam in [%g,%g]\n", a, b);
    }
    printf("%s h <= 1_(-1,1) for lam in [%g,%g]: %ld boxes, least margin inside %.1e, outside %.1e\n", ok ? "PROVED" : "FAILED", c.l0, c.l1, boxes, minIn, minOut);
    fflush(stdout); all = all && ok; if (!ok) break;
  }
  return all ? 0 : 1;
}
