// 3 <= lam <= 400, that is 1/20 <= c <= 0.578: proof of D(lam,y) > 0 except at y = 1, without a split of the jumps. Section 6 of the paper.
//   large CELL        one of the cells 0..21, or "large all"
//   large values      enclosures at sample points, for check.py
// Kernel kappa(u) = exp(-b u^2) with K = 1/lam and one number b on each cell, 6 sqrt(lam) <= b <= 6.72 sqrt(lam).
//   D = 2 int f+ lam phi0 (psi_1 - psi_y) ds + 2 int f- (phi0 - e^(-lam psi_y)) ds,  phi0 = e^(-lam psi_1), t = 2 pi s.
// f changes its sign once (Lemma 4), from + to -. The integrals stop at s = 3; the rest is below 1e-15.
#include "iv.h"
#include <array>
#include <chrono>
#include <cstring>
static const int CELLS = 22;
static const double PAD = 1e-10;   // covers the quadrature error and the integral over s > 3, see the paper
static double cellEnd(int k) { return k == 0 ? 3 : k == CELLS ? 400 : 3 * std::exp(k * std::log(400. / 3) / CELLS); }
static double bb;
static I b() { return I(bb); }

static I bessel(double lam) {      // A = 2 lam (I0/I1 - 1)
  I L(lam), q = sq(L) / I(4), N(0), D(0), t(1);
  for (int k = 0; k < 60 + (int)(2 * lam); k++) { N = N + t; D = D + t / I(k + 1); t = t * q / I((k + 1.) * (k + 1.)); }
  N.b *= 1 + 1e-14; D.b *= 1 + 1e-14;
  I A = I(2) * (I(2) * N / D - L);
  return PLANT == 1 ? A * I(1.0001) : A;
}
struct Node { I s, t, t2, w, sn, csn, psi1, k0, k1, k2; int sign; };
// k0, k1, k2: the part (1/2)kappa(s) - (1/4)(kappa(s-1) + kappa(s+1)) of f/K and its derivatives in s
static std::vector<Node> nodes;
static std::vector<I> fC, fB, dfB, phC, phB;
static I LB, AB; static double lc;

static void fill(Node &n) {
  n.t = TPI * n.s; n.t2 = sq(n.t); n.csn = Cos(n.t); n.psi1 = meet(I(1) - n.csn, I(0, 2));
  if (n.s.b > 1) n.sn = I(0); else if (n.s.a > .75) n.sn = -(Sin(TPI * (I(1) - n.s)) / TPI); else n.sn = Sin(n.t) / TPI;
  I u[3] = {n.s, n.s - I(1), n.s + I(1)}, k[3][3];
  for (int i = 0; i < 3; i++) {
    I q = sq(u[i]); k[i][0] = Exp(-(b() * q)); k[i][1] = -(I(2) * b() * u[i] * k[i][0]); k[i][2] = (I(4) * sq(b()) * q - I(2) * b()) * k[i][0];
  }
  auto part = [&](int j) { return k[0][j] / I(2) - (k[1][j] + k[2][j]) / I(4); };
  n.k0 = part(0); n.k1 = part(1); n.k2 = part(2);
}
static I f(const Node &n, I A, I K) { return (n.s.b <= 1 ? I(1) - n.s + A * n.sn : I(0)) + K * n.k0; }
static int sign(double a, double b1, I A, I K) {
  if (a >= 1) return -1;
  if (b1 <= .5) return 1;
  Node n; n.s = I(a, b1); fill(n); I v = f(n, A, K);
  if (v.a >= 0) return 1;
  if (v.b <= 0) return -1;
  if (b1 - a < .02) {              // mean value form in s; the derivative of the kernel part is at most K sqrt(2b/e)
    Node c; c.s = I(.5 * (a + b1)); fill(c);
    I e = K * I(std::sqrt(.7358 * bb) * 1.0001) * I(-1, 1), d = -I(1) + A * n.csn + e, r = f(c, A, K) + d * I(-(b1 - a) * .500001, (b1 - a) * .500001);
    if (r.a >= 0) return 1;
    if (r.b <= 0) return -1;
  }
  return 0;
}
typedef std::array<double, 3> Piece;
static void split(double a, double b1, I A, I K, std::vector<Piece> &out) {
  int g = sign(a, b1, A, K);
  if (g || b1 - a < 1. / 40000) { out.push_back({a, b1, (double)g}); return; }
  double m = .5 * (a + b1); split(a, m, A, K, out); split(m, b1, A, K, out);
}
static I dAof(I A, I L) { return I(2) * (I(1) - A) + A * (I(4) - A) / (I(2) * L); }
static void setup(I L) {
  I Ac = bessel(lc), A(bessel(L.b).a, bessel(L.a).b), dA = dAof(A, L), K = I(1) / L, Kc = I(1) / I(lc), dK = -(I(1) / sq(L));   // A decreases in lam
  AB = A;
  std::vector<Piece> p; for (int i = 0; i < 96; i++) split(i / 32., (i + 1) / 32., A, K, p);
  nodes.clear(); double mx = min(.125, .3 / std::sqrt(L.b));
  for (size_t i = 0; i < p.size();) {
    double a = p[i][0], e = p[i][1]; int g = (int)p[i][2]; size_t j = i + 1;
    if (g == 0) { Node n; n.s = I(a, e); fill(n); n.w = I(2) * (I(e) - I(a)); n.sign = 0; nodes.push_back(n); i = j; continue; }
    while (j < p.size() && p[j][2] == g && p[j][0] != 1.0) e = p[j++][1];
    int k = (int)std::ceil((e - a) / mx);
    for (int q = 0; q < k; q++) {
      double u = a + (e - a) * q / k, v = q == k - 1 ? e : a + (e - a) * (q + 1) / k;
      for (int r = 0; r < 20; r++) { Node n; n.s = node(u, v, r); fill(n); n.w = weight2(u, v, r); n.sign = g; nodes.push_back(n); }
    }
    i = j;
  }
  fC.clear(); fB.clear(); dfB.clear(); phC.clear(); phB.clear();
  for (auto &n : nodes) {
    fC.push_back(f(n, Ac, Kc)); fB.push_back(f(n, A, K)); dfB.push_back((n.s.b <= 1 ? dA * n.sn : I(0)) + dK * n.k0);
    phC.push_back(Exp(-(I(lc) * n.psi1))); phB.push_back(Exp(-(L * n.psi1)));
  }
}
// c0, c1, c2 = g, g', g'' for g(z) = (1-cos z)/z^2 on the interval z. |g''| <= 1/12, |g'''| <= 1/20.
static void Cg(I z, I &c0, I &c1, I &c2, bool second) {
  double m = mid(z), w = .5 * (z.b - z.a) * 1.0000001 + 1e-300, q = m * m, v0, v1, v2 = 0;
  if (std::fabs(m) < .3) {         // six terms of the series
    v0 = .5 - q / 24 + q * q / 720 - q * q * q / 40320 + q * q * q * q / 3628800 - q * q * q * q * q / 479001600;
    v1 = m * (-1. / 12 + q / 180 - q * q / 6720 + q * q * q / 453600 - q * q * q * q / 47900160);
    v2 = -1. / 12 + q / 60 - q * q / 1344 + q * q * q / 64800 - q * q * q * q * 9 / 47900160;
  } else {
    double s = std::sin(m), c = std::cos(m), o = 2 * std::sin(m / 2) * std::sin(m / 2);
    v0 = o / q; v1 = (m * s - 2 * o) / (q * m); if (second) v2 = (q * c - 4 * m * s + 6 * o) / (q * q);
  }
  double e = 2e-14 / (.1 + q), r0 = std::fabs(v1) * w + w * w / 24 + e * .05 + 1e-15, r1 = w / 12 + e;   // e: rounding and the rest of the series
  c0 = meet(I(v0 - r0, v0 + r0), I(0, .5)); c1 = meet(I(v1 - r1, v1 + r1), I(-.17, .17));
  if (second) { double r2 = w / 20 + e * 5 + 1e-12; c2 = meet(I(v2 - r2, v2 + r2), I(-1. / 12 - 1e-12, 1. / 12 + 1e-12)); }
}
struct Val { I D, Dl, Dy; };
// tail: psi_y is replaced by [0, 2/y^2]
static Val eval(I L, I y, bool centre, bool tail) {
  Val o; I one(1); const std::vector<I> &F = centre ? fC : fB, &phi = centre ? phC : phB;
  for (size_t i = 0; i < nodes.size(); i++) {
    const Node &n = nodes[i]; if (phi[i].b < 1e-30 && n.sign == 1) continue;   // inside PAD
    I py, pd, T, Tl, Ty, c0, c1, c2;
    if (tail) py = I(0, up(2 / (y.a * y.a))); else { Cg(n.t * y, c0, c1, c2, false); py = n.t2 * c0; pd = n.t2 * n.t * c1; }
    if (n.sign >= 0) {
      I z = n.psi1 - py;
      if (!tail) { I a0, a1, a2; Cg(n.t, a0, a1, a2, false); z = meet(z, n.t2 * (a0 - c0)); }
      T = L * phi[i] * z;
      if (PLANT == 2) T = T * I(1.0001);
      if (!centre) { Tl = phi[i] * z * (one - L * n.psi1); Ty = -(L * phi[i] * pd); if (PLANT == 3) Tl = phi[i] * z; }
    }
    if (n.sign <= 0) {
      I e = Exp(-(L * py)), Q = e - phi[i], Ql, Qy;
      if (!centre) { Ql = n.psi1 * phi[i] - py * e; Qy = -(L * pd * e); }
      if (n.sign < 0) { T = Q; Tl = Ql; Ty = Qy; } else { T = hull(T, Q); Tl = hull(Tl, Ql); Ty = hull(Ty, Qy); }
    }
    I wf = n.w * F[i]; o.D = o.D + wf * T;
    if (!centre) { o.Dl = o.Dl + n.w * (dfB[i] * T + F[i] * Tl); o.Dy = o.Dy + wf * Ty; }
  }
  if (PLANT == 7) o.D = o.D - I(.01);
  I pad(-PAD, PAD); o.D = o.D + pad; o.Dl = o.Dl + pad; o.Dy = o.Dy + pad; return o;
}
// enclosure of y^2 D_yy from Lemma 5 of the paper
static I Dyy(I L, I y) {
  I A = AB, K = I(1) / L, a = A - I(1), J(0), W(0), c0, c1, c2; double sa = 9, sb = -9;
  for (size_t i = 0; i < nodes.size(); i++) {
    const Node &n = nodes[i]; if (phB[i].b < 1e-30 && n.sign == 1) continue;
    Cg(n.t * y, c0, c1, c2, true);
    if (n.sign >= 0) { I x = n.w * fB[i] * (L * phB[i] * sq(n.t2) * c2); J = J - (n.sign ? x : hull(I(0), x)); }
    if (n.sign <= 0) {
      bool left = n.s.b <= 1;
      I f1 = (left ? A * n.csn - I(1) : I(0)) + K * n.k1, f2 = (left ? -(TPI * TPI * A * n.sn) : I(0)) + K * n.k2, q = L * n.t2 * c0;
      I br = sq(n.s) * f2 + n.s * f1 * (I(4) - I(4) * q) + fB[i] * (I(2) - I(PLANT == 4 ? 9.99 : 10) * q + I(4) * sq(q)), x = -(n.w / I(2) * br * Exp(-q));
      W = W + (n.sign ? x : hull(I(0), x));
      if (!n.sign) { sa = min(sa, n.s.a); sb = max(sb, n.s.b); }
    }
  }
  if (sb - sa > .02 || sb < sa) return I(-1e9, 1e9);
  Cg(TPI * y, c0, c1, c2, false); if (PLANT != 5) W = W + a * Exp(-(L * sq(TPI) * c0));   // the jump of p' at s = 1
  Node n; n.s = I(sa, sb); fill(n); Cg(n.t * y, c0, c1, c2, false);                        // the zero s0 of f
  I slope = A * n.csn - I(1) + K * n.k1; if (slope.b >= 0) return I(-1e9, 1e9);             // f' < 0 there, so this zero is simple
  if (PLANT != 6) W = W - sq(n.s) * slope * Exp(-(L * n.t2 * c0));
  return sq(y) * J - I(2) * W + I(-PAD, PAD);
}

static long boxes = 0, lamboxes = 0; static double minD = 9, minY = 9;
static int positive(I y, bool tail, int depth) {   // 1: D > 0 on the box; 0: halve the lam-box; -1: D <= 0 at the centre
  boxes++; Val c = eval(I(lc), tail ? y : I(mid(y)), true, tail), b1 = eval(LB, y, false, tail);
  double el = .5000001 * (LB.b - LB.a) * mag(b1.Dl), ey = tail ? 0 : .5000001 * (y.b - y.a) * mag(b1.Dy), lo = c.D.a - (el + ey) * 1.0000001;
  if (lo > 0) { minD = min(minD, lo * lc * std::sqrt(lc)); return 1; }
  if (c.D.b <= 0) { printf("NEGATIVE at lam=%g y=%g D=%g\n", lc, mid(y), c.D.b); return -1; }
  if ((el > .7 * c.D.a && el > ey) || depth > 30 || tail) return 0;
  double m = mid(y); int r = positive(I(y.a, m), tail, depth + 1); return r == 1 ? positive(I(m, y.b), tail, depth + 1) : r;
}
static bool convex(I y, int depth) {
  boxes++; double g = Dyy(LB, y).a;
  if (g > 0) { minY = min(minY, g * lc * std::sqrt(lc)); return true; }
  if (depth > 11) return false;
  double m = mid(y); return convex(I(y.a, m), depth + 1) && convex(I(m, y.b), depth + 1);
}
static bool lambox(double a, double e, int depth) {
  LB = I(a, e); lc = .5 * (a + e); setup(LB);
  double yl = lc < 6 ? .9 : .94, yr = 1 + min(.1, .16 / std::cbrt(lc)), Y = max(8., 2.6 * std::sqrt(lc));   // window [yl, yr] around y = 1
  int r = convex(I(yl, yr), 0);
  if (r == 1) r = positive(I(Y), true, 0);
  if (r == 1) r = positive(I(0, yl), false, 0);
  if (r == 1) r = positive(I(yr, 2.6), false, 0);
  if (r == 1) r = positive(I(2.6, Y), false, 0);
  if (r == 1) { lamboxes++; return true; }
  if (r == -1 || depth > 12) { printf("FAILED on [%g,%g]\n", a, e); return false; }
  double m = .5 * (a + e); return lambox(a, m, depth + 1) && lambox(m, e, depth + 1);
}
static void setb(int k) { bb = 6 * std::sqrt(cellEnd(k + 1)) * 1.0001; }
static void values() {
  for (int k = 0; k < CELLS; k += 3) for (double y : {0., .5, .92, 1.03, 1.2, 1.9, 3.7}) {
    setb(k); lc = .5 * (cellEnd(k) + cellEnd(k + 1)); LB = I(lc); setup(LB);
    Val c = eval(LB, I(y), true, false), d = eval(LB, I(y), false, false); I Y = y > .9 && y < 1.1 ? Dyy(LB, I(y)) : I(-1e9, 1e9);
    printf("%.17g %.17g %.17g %.17g %.17g %.17g %.17g %.17g %.17g %.17g %.17g\n", bb, lc, y, c.D.a, c.D.b, d.Dl.a, d.Dl.b, d.Dy.a, d.Dy.b, Y.a, Y.b);
  }
}
int main(int argc, char **argv) {
  gauss();
  if (argc < 2) return 2;
  if (!strcmp(argv[1], "values")) { values(); return 0; }
  bool all = !strcmp(argv[1], "all"), ok = true; int from = all ? 0 : atoi(argv[1]), to = all ? CELLS : from + 1;
  for (int k = from; k < to && ok; k++) {
    auto T = std::chrono::steady_clock::now(); double a = cellEnd(k), e = cellEnd(k + 1); setb(k); boxes = lamboxes = 0; minD = minY = 9;
    if (!(I(bb).a >= up(up(6 * std::sqrt(e))) && bb <= 6.72 * std::sqrt(a) * .9999)) { puts("b is out of range"); return 1; }
    int n = (int)std::ceil(std::log(e / a) / .03); double u = a;
    for (int j = 0; j < n && ok; j++) { double v = j == n - 1 ? e : a * std::exp((j + 1) * std::log(e / a) / n); ok = lambox(u, v, 0); u = v; }
    printf("%s lam in [%g,%g] b=%.4f: %ld lam-boxes, %ld boxes, least bounds lam^1.5 D %.1e, lam^1.5 y^2 D_yy %.1e, %.0f s\n", ok ? "PROVED" : "FAILED", a, e, bb,
           lamboxes, boxes, minD, minY, std::chrono::duration<double>(std::chrono::steady_clock::now() - T).count());
    fflush(stdout);
  }
  return ok ? 0 : 1;
}
