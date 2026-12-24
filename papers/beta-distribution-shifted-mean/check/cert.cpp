// Interval certificate for the inequality Q(X,z,u) > 0 of the paper (Section 5). It does not depend on b.
//
//   cert big   CELLS                 b > 1:      0 <= X <= 4.75, 0 <= z <= 1, 0 <= u <= 1/2
//   cert small CELLS U0 X0 X1        0 < b < 1:  X0 <= X <= X1,  0 <= z <= 1, U0 <= u <= 1/2
//   cert point CELLS X z u           the lower bound for Q at one point
//
// On each box one of three things is proved:  "easy":  Case A (b > 1) or Case B (b < 1) of the paper applies;
// "excluded":  J_b(X) = 0 is impossible, because P(0,X) > 1 (b > 1) or J_1(X) > 0 (b < 1);  "Q":  Q > 0.
// If none works, the box is cut in two. At depth 0 the program gives up and prints NOT CERTIFIED.
//
// Arithmetic: doubles. Every operation is rounded outward with nextafter. The values of exp and expm1 are widened by four
// units in the last place; this assumes that the C library is accurate to four units.
// The macro PLANT (1, 2 or 3) plants an error, which has to lead to NOT CERTIFIED.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
using std::max; using std::min;
#ifndef PLANT
#define PLANT 0
#endif
static double dn(double x) { return std::nextafter(x, -INFINITY); }
static double up(double x) { return std::nextafter(x, INFINITY); }
static double dn4(double x) { return dn(dn(dn(dn(x)))); }
static double up4(double x) { return up(up(up(up(x)))); }

struct I { double a, b; I(double x = 0) : a(x), b(x) {} I(double x, double y) : a(x), b(y) {} };
static I operator+(I x, I y) { return I(dn(x.a + y.a), up(x.b + y.b)); }
static I operator-(I x, I y) { return I(dn(x.a - y.b), up(x.b - y.a)); }
static I operator*(I x, I y) {
  double p = x.a * y.a, q = x.a * y.b, r = x.b * y.a, s = x.b * y.b;
  return I(dn(min(min(p, q), min(r, s))), up(max(max(p, q), max(r, s))));
}
static I inv(I x) {                                  // for x >= 0
  if (x.a <= 0) return I(x.b > 0 ? dn(1 / x.b) : 0, INFINITY);
  return I(dn(1 / x.b), up(1 / x.a));
}
static I operator/(I x, I y) { return x * inv(y); }
static I Exp(I x) { return I(dn4(std::exp(x.a)), up4(std::exp(x.b))); }
static I cap(I x, double a, double b) { return I(max(x.a, a), min(x.b, b)); }
static I hull(I x, I y) { return I(min(x.a, y.a), max(x.b, y.b)); }

// phi(x) = (1-e^-x)/x, decreasing
static I phi1(double x) {
  if (x <= 0) return I(1);
  if (x < 1e-3) { I X(x); return I(1) - X * I(.5) + X * X * I(0, 0.1666666666666667); }
  return I(dn4(-std::expm1(-x)), up4(-std::expm1(-x))) / I(x);
}
static I phi(I x) { return I(phi1(x.b).a, phi1(x.a).b); }

// l(x) = coth(x/2)/2 - 1/x, increasing; l' is decreasing. For x < 1 alternating series with decreasing terms.
static I l1(double x) {
  I X(x);
  if (x == 0) return I(0);
  if (x < 1) {
    I Y = X * X, s = X / I(12) - X * Y / I(720) + X * Y * Y / I(30240), t = X * Y * Y * Y / I(1209600);
    return I((s - t).a, s.b);
  }
  return I(.5) + inv(Exp(X) - I(1)) - inv(X);
}
static I l(I x) { return I(l1(x.a).a, l1(x.b).b); }
static I lp1(double x) {
  I X(x);
  if (x < 1) {
    I Y = X * X, s = I(1) / I(12) - Y / I(240) + Y * Y / I(6048), t = Y * Y * Y / I(172800);
    return I((s - t).a, s.b);
  }
  I e = Exp(X), d = e - I(1);
  return inv(X * X) - e / (d * d);
}
static I lp(I x) { return I(lp1(x.b).a, lp1(x.a).b); }

// kappa solves k + h(1-e^-k) = q. It increases in q and decreases in h. Newton's method, then a verified bound.
static double newton(double h, double q) {
  double k = q / (1 + h);
  for (int i = 0; i < 60; i++) {
    double g = k - h * std::expm1(-k) - q, n = k - g / (1 + h * std::exp(-k));
    if (!(n > 0)) n = k / 2;
    if (std::fabs(n - k) < 1e-15 * (1 + k)) return n;
    k = n;
  }
  return k;
}
static I defect(double h, double q, double k) { I K(k); return K + I(h) * (I(1) - Exp(I(-k))) - I(q); }
static double kappa_lo(double h, double q) {
  if (q <= 0) return 0;
  double k = newton(h, q) * (1 - 1e-13) - 1e-15;
  for (int i = 0; i < 200; i++) { if (k <= 0) return 0; if (defect(h, q, k).b <= 0) return k; k = k * (1 - 1e-12) - 1e-14; }
  return 0;
}
static double kappa_hi(double h, double q) {
  if (q <= 0) return 0;
  double k = newton(h, q) * (1 + 1e-13) + 1e-15;
  for (int i = 0; i < 200; i++) { if (k >= q) return q; if (defect(h, q, k).a >= 0) return k; k = k * (1 + 1e-12) + 1e-14; }
  return q;
}

// P(0,X) = int_0^1 e^{-uXv} / (1-v+v phi(Xv)) dv > 1 ?  The denominator decreases in v.
static bool P0_above_1(I X, I u) {
  const int n = 2048;
  if (u.a >= .36) return false;                      // hopeless, saves time
  double s = 0;
  for (int i = 0; i < n; i++) {
    I v0(double(i) / n), v1(double(i + 1) / n), den = I(1) - v0 + v0 * phi(X * v0);
    s = dn(s + dn((Exp(I(0) - u * X * v1) / den).a / n));
  }
  return s > 1;
}
// J_1(X)/X = int_0^1 e^{-uXs} phi(X(1-s)) ds - phi(X) > 0 ?
static bool J1_positive(I X, I u) {
  const int n = 1024;
  double s = 0;
  I all = phi(X);
  for (int i = 0; i < n; i++)
    s = dn(s + dn((Exp(I(0) - u * X * I(double(i + 1) / n)) * phi(X * I(1 - double(i) / n)) / all).a / n));
  return s > 1;
}
static bool case_A(I X, I u) { return u.a >= (I(.5) - l(X)).b; }            // u >= 1/X - 1/(e^X-1)
static bool case_B(I X, I u) { return (Exp(I(0) - u * X) / phi(X)).b <= 1; } // u >= log(X/(1-e^-X))/X

static int CELLS;
// Lower bound for Q = T1 + M j,  T1 = int v(1-v)(-g'')(Xv) dv,  j = int (1-v) g'(Xv) dv,  M a weighted mean.
// Boxes with J_0(X) = X^2 j <= 0 need no test, because J_0 > 0 at a zero of J_b. So only j >= 0 is considered.
static double Q_lower(I X, I z, I u) {
  const I d = I(.5) - u, cell = I(1) / I(CELLS), c = I(1) - u;
  I T1(0), j(0), num(0), den(0);
  for (int i = 0; i < CELLS; i++) {
    I v(i == 0 ? 0 : dn(double(i) / CELLS), i == CELLS - 1 ? 1 : up(double(i + 1) / CELLS));
    I w = X * v; w.a = max(w.a, 0.);                 // omega
    I o = cap(I(1) - v, 0, 1), mu = v * phi(w); mu.a = max(mu.a, 0.);        // mu = (1-e^{-omega})/X
    I E = Exp(I(0) - u * w) / phi(w);                // g+1
    I dl = d - l(w), sq = dl * dl; if (dl.a <= 0 && dl.b >= 0) sq.a = 0;
    T1 = T1 + cell * (v * o * (E * (lp(w) - sq)));
    j = j + cell * (o * E * dl);
    // h = o/mu, r = 1/(1+h e^-kappa), p = 1/(1+h e^-omega)
    double h_lo = max((I(o.a) / I(mu.b)).a, 0.), h_hi = mu.a > 0 ? (I(o.b) / I(mu.a)).b : INFINITY;
    I q = z * X; q.a = max(q.a, 0.);
    double k_lo = std::isinf(h_hi) ? 0 : kappa_lo(h_hi, q.a), k_hi = min(kappa_hi(h_lo, q.b), w.b);
    I oy = o * Exp(I(-k_hi, -k_lo)), os = o * Exp(I(0) - w), D = mu + oy; D.a = max(D.a, 1e-300);
    I r = cap(I(mu.a > 0 ? inv(I(1) + I(oy.b) / I(mu.a)).a : 0, inv(I(1) + I(max(oy.a, 0.)) / I(mu.b)).b), 0, 1);
    I p = cap(I(mu.a > 0 ? inv(I(1) + I(os.b) / I(mu.a)).a : 0, inv(I(1) + I(max(os.a, 0.)) / I(mu.b)).b), 0, 1);
    // weight e^{-u omega} r^2 (1-r)/mu = e^{-u omega} r(1-r)/D; r(1-r), p(c-p) and r(2-3r) are concave
    I e0 = I(r.a) * (I(1) - I(r.a)), e1 = I(r.b) * (I(1) - I(r.b));
    I rr(max(min(e0.a, e1.a), 0.), (r.a <= .5 && r.b >= .5) ? .25 : max(e0.b, e1.b));
    I weight = Exp(I(0) - u * w) * rr / D;
    I g1 = hull(I(p.a) * (c - I(p.a)), I(p.b) * (c - I(p.b)));
    if (p.b >= c.a / 2 && p.a <= c.b / 2) g1.b = max(g1.b, (c * c * I(.25)).b);
    I g2 = hull(I(r.a) * (I(2) - I(3) * I(r.a)), I(r.b) * (I(2) - I(3) * I(r.b)));
    if (r.a <= 1. / 3 && r.b >= 1. / 3) g2.b = max(g2.b, 0.33333333333333343);
#if PLANT == 1
    I G = g1 - z * g2;                               // planted: wrong sign
#else
    I G = g1 + z * g2;
#endif
    num = num + weight * G; den = den + weight;
  }
  double M = num.a >= 0 ? dn(num.a / den.b) : dn(num.a / den.a);
  return dn(T1.a + (M >= 0 ? dn(M * max(j.a, 0.)) : dn(M * max(j.b, 0.))));
}

static bool big;                                     // b > 1
static long boxes, by_Q, excluded, easy;
static bool cover(I X, I z, I u, int depth) {
  boxes++;
  if (PLANT != 3 && (big ? case_A(X, u) : case_B(X, u))) { easy++; return true; }
  if (PLANT != 2 && (big ? P0_above_1(X, u) : J1_positive(X, u))) { excluded++; return true; }
  if (Q_lower(X, z, u) > 0) { by_Q++; return true; }
  if (depth == 0) {
    printf("undecided: X=[%g,%g] z=[%g,%g] u=[%g,%g]\n", X.a, X.b, z.a, z.b, u.a, u.b);
    return false;
  }
  double sX = (X.b - X.a) / 2, sz = (z.b - z.a) / 6, su = (u.b - u.a) * 1.5;
  if (sX >= sz && sX >= su) { double m = (X.a + X.b) / 2; return cover(I(X.a, m), z, u, depth - 1) && cover(I(m, X.b), z, u, depth - 1); }
  if (su >= sz) { double m = (u.a + u.b) / 2; return cover(X, z, I(u.a, m), depth - 1) && cover(X, z, I(m, u.b), depth - 1); }
  double m = (z.a + z.b) / 2;
  return cover(X, I(z.a, m), u, depth - 1) && cover(X, I(m, z.b), u, depth - 1);
}

int main(int n, char **s) {
  if (n < 3) return 2;
  CELLS = atoi(s[2]);
  if (!strcmp(s[1], "point") && n == 6) { printf("%.9f\n", Q_lower(I(atof(s[3])), I(atof(s[4])), I(atof(s[5])))); return 0; }
  big = !strcmp(s[1], "big");
  if (!big && (strcmp(s[1], "small") || n != 6)) return 2;
  const double U0 = big ? 0 : atof(s[3]), X0 = big ? 0 : atof(s[4]), X1 = big ? 4.75 : atof(s[5]);
  const int steps = int(std::ceil((X1 - X0) / (big ? .125 : .25))), depth = big ? 16 : 24;
  bool ok = true;
  if (big) {                                         // P(0,X) > 1 at X = X1, u = 1/X1, and so for all X >= X1, u <= 1/X
    ok = P0_above_1(I(X1), inv(I(X1)));
    printf("b > 1, no zero of J_b with X >= %g outside Case A: %s\n", X1, ok ? "yes" : "NO");
  } else {                                           // Case B at (X1, U0), and so for all X >= X1, u >= U0
    printf("b < 1, u >= %g, X in [%g, %g]; Case B for all X >= %g: %s\n", U0, X0, X1, X1, case_B(I(X1), I(U0)) ? "yes" : "no");
  }
  for (int i = 0; i < steps && ok; i++) {
    I X(X0 + (X1 - X0) * i / steps, i == steps - 1 ? X1 : X0 + (X1 - X0) * (i + 1) / steps);
    for (int k = 0; k < 4 && ok; k++)
      for (int m = 0; m < 8 && ok; m++)
        ok = cover(X, I(k / 4., (k + 1) / 4.), I(U0 + (.5 - U0) * m / 8, m == 7 ? .5 : U0 + (.5 - U0) * (m + 1) / 8), depth);
  }
  printf("boxes %ld: Q > 0 on %ld, excluded %ld, easy %ld\n%s\n", boxes, by_Q, excluded, easy, ok ? "CERTIFIED" : "NOT CERTIFIED");
  return !ok;
}
