// 0 < lam <= 3, that is c >= 0.578: proof of D(lam,alpha,y) > 0 except at (alpha,y) = (0,1). Section 5 of the paper.
//   small CELL [PART PARTS]   one line of the table of parameters, or one of PARTS equal parts of it
//   small values              enclosures at sample points, for check.py
// The program works with H = D/lam and theta = alpha/lam:
//   H = (1-p0)/lam - 2 int f+ P+ ds + 2 int f- P- ds,  t = 2 pi s,  b = 1-theta,
//   P+ = r E(lam r) - b (psi_1 - psi_y) e^(-lam r),  r = b psi_1 + theta t^2/2,
//   P- = q E(lam q),  q = b psi_y + theta kappa,     E(z) = (1-e^(-z))/z.
#include "iv.h"
#include <array>
#include <chrono>
#include <cstring>
struct Cell { double l0, l1, x0, a1, b1, a4, b4; int n; };   // K1 = a1 + b1 lam, K4 = a4 + b4 lam; n first pieces in lam
static const Cell cells[] = {
#include "cells.h"
};
static const double PAD = 1e-9;                              // covers the quadrature error, see the paper
static const double YL = .87, YR = 1.18, TH0 = .06, YMAX = 6;   // window around y = 1

// E decreases from 1, E' increases from -1/2 to 0
static double e0(double z) { return z == 0 ? 1 : -std::expm1(-z) / z; }
static I EE(I z) { z.a = max(0., z.a); return I(max(0., wdn(wdn(e0(z.b)))), min(1., wup(wup(e0(z.a))))); }
static double e1(double z) {
  if (z >= .5) return (std::exp(-z) * (1 + z) - 1) / (z * z);
  double s = 0, t = 1;
  for (int n = 0; n < 18; n++) { s += (n % 2 ? 1 : -1) * t * (n + 1) / ((n + 1.) * (n + 2.)); t *= z / (n + 1); }
  return s;
}
static I EE1(I z) { z.a = max(0., z.a); return I(max(-.5, e1(z.a) - 1e-13), min(0., e1(z.b) + 1e-13)); }

// A = 2(v - lam) with v = lam I0/I1, and A' = 2(v' - 1), v' = lam - v(v-2)/lam
static void bessel(I L, I &A, I &dA) {
  I q = sq(L) / I(4), N(0), D(0), S(0), t(1), u(1);
  for (int k = 0; k < 14; k++) { N = N + t; D = D + t / I(k + 1); t = t * q / I((k + 1.) * (k + 1.)); }
  N.b += 1e-15; D.b += 1e-15;
  for (int k = 1; k < 14; k++) { if (k > 1) u = u * q / I((double)k * k); S = S + u * I((double)k) / I(k + 1.); }
  S.b += 1e-15;
  I v = I(2) * N / D, w = I(2) * S * L / I(4) / D;           // w = (v-2)/lam
  A = I(2) * (v - L); dA = I(2) * (L - v * w - I(1));
  if (PLANT == 1) A = A * I(1.0001);
}
// (1-p0)/lam = sum over n >= 1 of (-1)^(n+1) a_n lam^(n-1), a_n = C(2n,n)/(2^n n!), and its derivative (increasing in lam)
static I P0(double l) {
  I s(0), a(1), x(1);
  for (int n = 1; n < 60; n++) { a = a * I(2. * n - 1) / I((double)n * n); s = (n % 2) ? s + a * x : s - a * x; x = x * I(l); }
  if (PLANT == 2) s = s - I(1e-3);
  if (PLANT == 8) s = s - I(.05);
  return I(s.a - 1e-12, s.b + 1e-12);
}
static I dP0(double l) {
  I s(0), a(1), x(1);
  for (int n = 1; n < 60; n++) {
    a = a * I(2. * n - 1) / I((double)n * n);
    if (n >= 2) { s = (n % 2) ? s + a * x * I(n - 1.) : s - a * x * I(n - 1.); x = x * I(l); }
  }
  return I(s.a - 1e-12, s.b + 1e-12);
}

struct Node { I s, t, w, sn, k1, k4, kap, psi1, t22; int sign; };   // sign of f on the piece; 0: a piece that contains a zero of f
static std::vector<Node> nodes;
static std::vector<I> fC, fB, dfB;                            // f at the centre of the lam-box, on the box, df/dlam on the box
static Cell C;

static void fill(Node &n) {
  n.t = TPI * n.s; I c1 = Cos(n.t); n.psi1 = I(1) - c1; n.t22 = sq(n.t) / I(2);
  bool left = n.s.b <= 1; n.sn = left ? Sin(n.t) / TPI : I(0);
  I c = Cos(PI * n.s), cc = meet((I(1) + c) / I(2), I(0, 1)), ss = meet((I(1) - c) / I(2), I(0, 1));   // cos^2, sin^2 of pi s/2
  n.k1 = (left ? cc / I(2) : I(0)) - ss / I(4);
  n.k4 = (left ? sq(sq(cc)) / I(2) : I(0)) - sq(sq(ss)) / I(4);
  n.kap = (I(1) - Cos(n.t * I(C.x0))) / sq(I(C.x0));
  if (PLANT == 3) n.kap = n.t22;
}
static I f(const Node &n, I A, I K1, I K4) {
  I v = n.s.b <= 1 ? I(1) - n.s + A * n.sn : I(0);
  return v + K1 * n.k1 + K4 * n.k4;
}
static int sign(double a, double b, I A, I K1, I K4) {
  Node n; n.s = I(a, b); fill(n); I v = f(n, A, K1, K4);
  if (v.a >= 0) return 1;
  if (v.b <= 0) return -1;
  if (a >= 1) {   // f = -(sin^2/4)(K1 + K4 sin^6)
    I ss = meet((I(1) - Cos(PI * n.s)) / I(2), I(0, 1)), g = K1 + K4 * ss * ss * ss;
    if (g.a >= 0) return -1;
    if (g.b <= 0) return 1;
  }
  return 0;
}
typedef std::array<double, 3> Piece;
static void split(double a, double b, I A, I K1, I K4, std::vector<Piece> &out) {
  int g = sign(a, b, A, K1, K4);
  if (g || b - a < 1. / 4096) { out.push_back({a, b, (double)g}); return; }
  double m = .5 * (a + b); split(a, m, A, K1, K4, out); split(m, b, A, K1, K4, out);
}
static void setup(I L, double lc) {
  I A, dA, Ac, x; bessel(L, A, dA); bessel(I(lc), Ac, x);
  I K1 = I(C.a1) + I(C.b1) * L, K4 = I(C.a4) + I(C.b4) * L, K1c = I(C.a1) + I(C.b1) * I(lc), K4c = I(C.a4) + I(C.b4) * I(lc);
  std::vector<Piece> p;
  for (int i = 0; i < 128; i++) split(i / 64., (i + 1) / 64., A, K1, K4, p);
  nodes.clear();
  for (size_t i = 0; i < p.size();) {
    double a = p[i][0], b = p[i][1]; int g = (int)p[i][2]; size_t j = i + 1;
    if (g == 0) { Node n; n.s = I(a, b); fill(n); n.w = I(2) * (I(b) - I(a)); n.sign = 0; nodes.push_back(n); i = j; continue; }
    while (j < p.size() && p[j][2] == g && p[j][1] - a <= .1251 && !(a < 1 && p[j][1] > 1)) b = p[j++][1];
    for (int k = 0; k < 20; k++) { Node n; n.s = node(a, b, k); fill(n); n.w = weight2(a, b, k); n.sign = g; nodes.push_back(n); }
    i = j;
  }
  fC.clear(); fB.clear(); dfB.clear();
  for (auto &n : nodes) {
    fC.push_back(f(n, Ac, K1c, K4c)); fB.push_back(f(n, A, K1, K4));
    dfB.push_back((n.s.b <= 1 ? dA * n.sn : I(0)) + I(C.b1) * n.k1 + I(C.b4) * n.k4);
  }
}
struct Val { I H, Hl, Ht, Hy; };   // H without the term (1-p0)/lam, and its derivatives in lam, theta, y
// centre: only H, with f at the centre of the lam-box. tail: psi_y is replaced by [0, 2/YMAX^2]
static Val eval(I L, I th, I y, bool centre, bool tail) {
  Val o; I one(1), b = one - th, y2 = sq(y), y3 = y2 * y; const std::vector<I> &F = centre ? fC : fB;
  for (size_t i = 0; i < nodes.size(); i++) {
    const Node &n = nodes[i]; I py, pd, P, Pl, Pt, Py;
    if (tail) py = I(0, up(2 / (y.a * y.a)));
    else {
      I z = n.t * y, c = Cos(z); py = (one - c) / y2;
      if (!centre) pd = n.t * Sin(z) / y2 - I(2) * (one - c) / y3;
    }
    if (n.sign >= 0) {
      I r1 = b * n.psi1 + th * n.t22, r = L * r1, e = Exp(-r), d = b * (n.psi1 - py);
      P = r1 * EE(r) - e * d;
      if (PLANT == 4) P = r1 * EE(r) - I(1.0001) * e * d;
      if (!centre) {
        Pl = sq(r1) * EE1(r) + r1 * e * d; Pt = (n.psi1 - py) * e - e * (n.psi1 - n.t22) * (one + L * d); Py = e * b * pd;
        if (PLANT == 5) Pt = (n.psi1 - py) * e - e * (n.psi1 - n.t22);
      }
    }
    if (n.sign <= 0) {
      I q = b * py + th * n.kap, r = L * q, Q = q * EE(r), Ql, Qt, Qy;
      if (!centre) { I e = Exp(-r); Ql = sq(q) * EE1(r); Qt = e * (n.kap - py); Qy = e * b * pd; }
      if (n.sign < 0) { P = Q; Pl = Ql; Pt = Qt; Py = Qy; }
      else { P = hull(P, Q); Pl = hull(Pl, Ql); Pt = hull(Pt, Qt); Py = hull(Py, Qy); }
    }
    I wf = n.w * F[i]; o.H = o.H - wf * P;
    if (!centre) { o.Hl = o.Hl - n.w * (dfB[i] * P + F[i] * Pl); o.Ht = o.Ht - wf * Pt; o.Hy = o.Hy - wf * Py; }
  }
  I pad(-PAD, PAD); o.H = o.H + pad; o.Hl = o.Hl + pad; o.Ht = o.Ht + pad; o.Hy = o.Hy + pad; return o;
}
static I Hyy(I L, I y) {           // second derivative in y at theta = 0
  I one(1), H(0), y2 = sq(y), y3 = y2 * y, y4 = sq(y2);
  for (size_t i = 0; i < nodes.size(); i++) {
    const Node &n = nodes[i]; I z = n.t * y, c = Cos(z), s = Sin(z), P;
    I p1 = n.t * s / y2 - I(2) * (one - c) / y3, p2 = sq(n.t) * c / y2 - I(4) * n.t * s / y3 + I(6) * (one - c) / y4;
    if (n.sign >= 0) P = Exp(-(L * n.psi1)) * p2;
    if (n.sign <= 0) { I q = Exp(-(L * (one - c) / y2)) * (p2 - (PLANT == 6 ? I(.99) : I(1)) * L * sq(p1)); P = n.sign < 0 ? q : hull(P, q); }
    H = H - n.w * fB[i] * P;
  }
  return H + I(-PAD, PAD);
}

static long boxes = 0, lamboxes = 0; static double minH = 9, minT = 9, minY = 9; static I LB, Pc, dPB; static double lc;
// 1: H > 0 on the box; 0: the lam-box has to be halved; -1: H <= 0 at the centre
static int positive(I th, I y, bool tail, int depth) {
  boxes++;
  Val c = eval(I(lc), I(mid(th)), tail ? y : I(mid(y)), true, tail), b = eval(LB, th, y, false, tail);
  I Hc = c.H + Pc; const double u = 1.0000001;
  double el = .5 * (LB.b - LB.a) * u * mag(b.Hl + dPB), et = .5 * (th.b - th.a) * u * mag(b.Ht), ey = tail ? 0 : .5 * (y.b - y.a) * u * mag(b.Hy);
  double lo = Hc.a - (el + et + ey) * u;
  if (lo > 0) { minH = min(minH, lo); return 1; }
  if (Hc.b <= 0) { printf("NEGATIVE at lam=%g theta=%g y=%g H=%g\n", lc, mid(th), mid(y), Hc.b); return -1; }
  if (el > .6 * Hc.a || depth > 40) return 0;
  bool cut = et >= ey; double m = cut ? mid(th) : mid(y);
  int r = cut ? positive(I(th.a, m), y, tail, depth + 1) : positive(th, I(y.a, m), tail, depth + 1);
  return r != 1 ? r : cut ? positive(I(m, th.b), y, tail, depth + 1) : positive(th, I(m, y.b), tail, depth + 1);
}
static bool thetaSlope(I th, I y, int depth) {   // H_theta > 0
  boxes++; double g = eval(LB, th, y, false, false).Ht.a;
  if (g > 0) { minT = min(minT, g); return true; }
  if (depth > 12) return false;
  if (th.b - th.a > 4 * (y.b - y.a)) { double m = mid(th); return thetaSlope(I(th.a, m), y, depth + 1) && thetaSlope(I(m, th.b), y, depth + 1); }
  double m = mid(y); return thetaSlope(th, I(y.a, m), depth + 1) && thetaSlope(th, I(m, y.b), depth + 1);
}
static bool convex(I y, int depth) {             // H_yy > 0 at theta = 0
  boxes++; double g = Hyy(LB, y).a;
  if (g > 0) { minY = min(minY, g); return true; }
  if (depth > 8) return false;
  double m = mid(y); return convex(I(y.a, m), depth + 1) && convex(I(m, y.b), depth + 1);
}
static bool lambox(double a, double b, int depth) {
  LB = I(a, b); lc = .5 * (a + b); setup(LB, lc); Pc = P0(lc); dPB = I(dP0(a).a, dP0(b).b);
  int r = convex(I(YL, YR), 0) && thetaSlope(I(0, TH0), I(YL, YR), 0);
  if (r == 1 && PLANT != 7) r = positive(I(0, 1), I(YMAX), true, 0);
  if (r == 1) r = positive(I(TH0, 1), I(YL, YR), false, 0);
  if (r == 1) r = positive(I(0, 1), I(C.x0, YL), false, 0);
  if (r == 1) r = positive(I(0, 1), I(YR, YMAX), false, 0);
  if (r == 1) { lamboxes++; return true; }
  if (r == -1 || depth > 12) { printf("FAILED on [%g,%g]\n", a, b); return false; }
  double m = .5 * (a + b); return lambox(a, m, depth + 1) && lambox(m, b, depth + 1);
}
static void values() {
  const double T[][3] = {{0, 1, 1}, {.03, .95, 1}, {.3, 1.1, 1}, {.8, .6, 1}, {.1, 2.3, 1}, {1, 3.1, 1}, {.5, 5.7, 1}, {0, .55, 1}};
  for (int i = 0; i < (int)(sizeof cells / sizeof *cells); i++) for (auto &q : T) {
    C = cells[i]; double l = .5 * (C.l0 + C.l1); setup(I(l), l); I th(q[0]), y(q[1]);
    Val c = eval(I(l), th, y, true, false), b = eval(I(l), th, y, false, false); I H = c.H + P0(l), Hl = b.Hl + dP0(l), Y = Hyy(I(l), y);
    printf("%d %.17g %.17g %.17g %.17g %.17g %.17g %.17g %.17g %.17g %.17g %.17g %.17g %.17g\n", i, l, q[0], q[1], H.a, H.b, Hl.a, Hl.b, b.Ht.a, b.Ht.b, b.Hy.a, b.Hy.b, Y.a, Y.b);
  }
}
int main(int argc, char **argv) {
  gauss();
  if (argc > 1 && !strcmp(argv[1], "values")) { values(); return 0; }
  if (argc < 2) return 2;
  int c = atoi(argv[1]), part = argc > 3 ? atoi(argv[2]) : 1, parts = argc > 3 ? atoi(argv[3]) : 1; C = cells[c];
  auto T = std::chrono::steady_clock::now(); bool ok = true;
  for (int k = C.n * (part - 1) / parts; k < C.n * part / parts && ok; k++) {
    double a = k == 0 ? C.l0 : C.l0 + (C.l1 - C.l0) * k / C.n, b = k == C.n - 1 ? C.l1 : C.l0 + (C.l1 - C.l0) * (k + 1) / C.n;
    ok = lambox(a, b, 0);
  }
  printf("%s lam in [%g,%g] part %d of %d: %ld lam-boxes, %ld boxes, least bounds H %.1e, H_theta %.1e, H_yy %.1e, %.0f s\n", ok ? "PROVED" : "FAILED",
         C.l0, C.l1, part, parts, lamboxes, boxes, minH, minT, minY, std::chrono::duration<double>(std::chrono::steady_clock::now() - T).count());
  return ok ? 0 : 1;
}
