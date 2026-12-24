// The computer part of Theorem 1: for K users, I(S;Y) <= g(v) for all laws S with v = Var S + m^2/K, m = E S > 0, m^2 <= K v,
// except the parts that are done by hand in the paper (a_0(v) <= 1/K at the right end, v <= 8/(K(K+1)) at the left end).
//
//   dual K               the full range; the last line must begin with CERTIFIED
//   dual K XA XB         only the slabs of width 1/8 in x = ln v that meet [XA,XB]
//   dual K XA XB N FILE  the same, and every N-th proved rectangle is written to FILE for check.py
//   dual K XA XB list    writes all rectangles to leaves.bin and all pairs to pairs.txt in the current folder, for second/
//   dual values          enclosures at sample points, for check.py
//
// Choices (triples, pairs) are made in double precision and are not trusted. All tests "proved or not" use iv.h.
#include "iv.h"
#include <cstdint>
#include <cstring>
#include <ctime>
static double K, T;                  // number of users, 1 - 1/K
static R KR;
static I TT, SQ2PI;

// ---------- 1. Choice of the multipliers (l, l1, l2): double precision, no proof value ----------
static double dpsi(double s) { return .5 * erf(s / M_SQRT2); }
static double dphi(double s) { return exp(-s * s / 2) / sqrt(2 * M_PI); }
static double gx(double x) {         // ln 2 - h(1/2 + x/2)
    x = fabs(x);
    if (x < .12) { double y = x * x, s = 0, p = y; for (int j = 1; j < 12; j++) { s += p / (2 * j * (2 * j - 1)); p *= y; } return s; }
    return .5 * ((1 + x) * log1p(x) + (x < 1 ? (1 - x) * log1p(-x) : 0));
}
static double dG(double s) {
    double as = fabs(s);
    if (as > 5) { double q = .5 * erfc(as / M_SQRT2); return M_LN2 + (q > 0 ? q * log(q) : 0) + (1 - q) * log1p(-q); }
    return gx(2 * dpsi(s));
}
static double dL(double s) {
    if (fabs(s) < 3) return 2 * atanh(2 * dpsi(s));
    double as = fabs(s), r = log1p(-.5 * erfc(as / M_SQRT2)) - log(.5 * erfc(as / M_SQRT2));
    return s > 0 ? r : -r;
}
struct Triple { double l, l1, l2; bool ok; };
static Triple best(double v, double m) {   // the best two-point law with mean m and variance V, then F'(a) = F'(b) = 0
    double V = v - m * m / K;
    if (V < .03 * v) V = .03 * v;
    double sd = sqrt(V);
    auto J = [&](double y) {
        double x = exp(y), a = m - sd * x, b = m + sd / x, pb = x * x / (1 + x * x), pa = 1 / (1 + x * x);
        double z = pa * dpsi(a) + pb * dpsi(b);
        return pa * dG(a) + pb * dG(b) - gx(2 * z);
    };
    double by = 0, bj = -1, step = .2, ya = log(sd / 25), yb = log(25 / sd);
    for (double y = ya; y <= yb; y += step) { double j = J(y); if (j > bj) { bj = j; by = y; } }
    const double gr = .6180339887498949;
    double lo = by - step, hi = by + step, c = hi - gr * (hi - lo), d = lo + gr * (hi - lo), jc = J(c), jd = J(d);
    for (int i = 0; i < 26; i++) {
        if (jc > jd) { hi = d; d = c; jd = jc; c = hi - gr * (hi - lo); jc = J(c); }
        else { lo = c; c = d; jc = jd; d = lo + gr * (hi - lo); jd = J(d); }
    }
    double y = (lo + hi) / 2;
    Triple t;
    auto mult = [&](double y, Triple& t) {
        double x = exp(y), a = m - sd * x, b = m + sd / x, pb = x * x / (1 + x * x), pa = 1 / (1 + x * x);
        double z = pa * dpsi(a) + pb * dpsi(b);
        t.l = 2 * atanh(2 * z);
        double da = dphi(a) * (dL(a) - t.l), db = dphi(b) * (dL(b) - t.l);
        t.l2 = (db - da) / (2 * (b - a));
        t.l1 = da - 2 * t.l2 * a;
        return (dG(a) - t.l * dpsi(a) - t.l1 * a - t.l2 * a * a) - (dG(b) - t.l * dpsi(b) - t.l1 * b - t.l2 * b * b);
    };
    double y0 = y - 1e-5, y1 = y + 1e-5, f0 = mult(y0, t), f1 = mult(y1, t);
    for (int i = 0; i < 4 && f1 != f0; i++) {
        double y2 = y1 - f1 * (y1 - y0) / (f1 - f0);
        if (!(fabs(y2 - y) < 1e-2)) break;
        y0 = y1; f0 = f1; y1 = y2; f1 = mult(y1, t);
    }
    if (!(fabs(y1 - y) < 1e-2)) y1 = y;
    mult(y1, t);
    t.ok = t.l2 > 0 && std::isfinite(t.l) && std::isfinite(t.l1);
    return t;
}

// ---------- 2. Upper bound for F(s) = G(s) - l psi(s) - l1 s - l2 s^2 over all real s ----------
struct Cell { R s1, s2, c; Pt p1, p2, pc; I G2, sph, ph, G; };   // [s1,s2], centre c; G'' and s phi(s) on the cell, phi and G at c
static std::vector<Cell> tab;
static const R S0 = 22, MB = 15;
static I phi(const Pt& z) { return z.E / SQ2PI; }
// G''(s) = (2/pi)(k(p) - 2p(-k'(p))), p = s^2. k and -k' decrease. Lower end: k(p2), p2, -k'(p1). Upper end: k(p1), p1, -k'(p2).
// s phi(s) lies between s1 phi(s2) and s2 phi(s1).
static void second(R s1, R s2, const Pt& A, const Pt& B, I& G2, I& sph) {
    I p1 = I(s1) * I(s1), p2 = I(s2) * I(s2);
    R lo = (I(B.k.a) - I(2) * I(p2.b) * I(std::max(A.mk.b, (R)0))).a;
    R hi = (I(A.k.b) - I(2) * I(std::max(p1.a, (R)0)) * I(std::max(PLANT == 13 ? A.mk.a : B.mk.a, (R)0))).b;
    G2 = I(2) / PI * I(lo, hi);
    if (PLANT == 6) G2 = I(G2.a - 0.05L, G2.b - 0.05L);
    sph = I((I(s1) * phi(B)).a, (I(PLANT == 12 ? s1 : s2) * phi(PLANT == 12 ? B : A)).b);
}
static Cell cell(R s1, R s2, const Pt& A, const Pt& B) {
    Cell c;
    c.s1 = s1; c.s2 = s2; c.c = (s1 + s2) / 2;
    c.p1 = A; c.p2 = B; c.pc = pt(I(c.c) * I(c.c));
    second(s1, s2, A, B, c.G2, c.sph);
    c.ph = phi(c.pc); c.G = c.pc.g;
    return c;
}
static void table() {
    std::vector<R> s;
    s.push_back(0);
    R x = 1e-4L;
    while (x < S0) { s.push_back(x); x *= 1.03L; if (x - s.back() > 0.03L) x = s.back() + (x < 6 ? 0.03L : x < 9 ? 0.1L : 1.0L); }
    s.push_back(S0);
    std::vector<Pt> P;
    for (R t : s) P.push_back(pt(I(t) * I(t)));
    for (size_t i = 0; i + 1 < s.size(); i++) tab.push_back(cell(s[i], s[i + 1], P[i], P[i + 1]));
}
// Taylor at c: F <= F(c) + F'(c)^2/(2|B|) if F'' <= B < 0 and |F'(c)| <= |B| h, otherwise F(c) + |F'(c)| h + B h^2/2.
static bool taylor(const Cell& c, I l, I l1, I l2, R B, R tgt, I& F1, bool& hopeless) {
    I s(c.c), F = c.G - l * c.pc.ps - l1 * s - l2 * s * s;
    hopeless = F.b > tgt;
    if (hopeless) return false;
    F1 = I(2) / PI * s * c.pc.k - l * c.ph - l1 - I(2) * l2 * s;
    R f1 = std::max(fabsl(F1.a), fabsl(F1.b)), h = up(std::max(c.s2 - c.c, c.c - c.s1)), add;
    if (B < 0 && f1 <= -B * h) add = up(up(f1 * f1) / (-2 * B));
    else add = up(up(f1 * h) + up(up(B * h) * h) * .5L);
    return up(F.b + add) <= tgt;
}
static bool below(const Cell& c, I l, I l1, I l2, R tgt, int d) {   // is F <= tgt on the cell?
    I F2 = c.G2 + l * c.sph - I(2) * l2, F1;                        // F'' = G'' + l s phi(s) - 2 l2
    R B = F2.b;
    bool hopeless;
    if (taylor(c, l, l1, l2, B, tgt, F1, hopeless)) return true;
    if (hopeless || d > 26) return false;
    double B2 = (double)(F2.a + B) / 2;
    if (B2 < 0) {                                                   // new centre: the estimated maximum
        R cs = c.c + (R)((double)(F1.a + F1.b) / 2 / (-B2)), w = c.s2 - c.s1;
        if (cs > c.s1 + .02L * w && cs < c.s2 - .02L * w && cs != c.c && B < 0) {
            Cell e = c;
            e.c = cs; e.pc = pt(I(cs) * I(cs)); e.ph = phi(e.pc); e.G = e.pc.g;
            if (taylor(e, l, l1, l2, B, tgt, F1, hopeless)) return true;
            if (hopeless) return false;
        }
    }
    return below(cell(c.s1, c.c, c.p1, c.pc), l, l1, l2, tgt, d + 1) && below(cell(c.c, c.s2, c.pc, c.p2), l, l1, l2, tgt, d + 1);
}
static bool max_below(const Triple& t, R tgt) {                     // F <= tgt on the whole line; -s: change the signs of l and l1
    I l((R)t.l), l1((R)t.l1), l2((R)t.l2);
    if (!((R)t.l2 * 2 * S0 > up(fabsl((R)t.l1)))) return false;     // |s| >= S0: ln 2 - l psi - l1 s - l2 s^2 decreases in |s|
    for (int sg = -1; sg <= 1; sg += 2) {
        I a = sg > 0 ? l : -l, a1 = sg > 0 ? l1 : -l1, ps(tab.back().p2.ps.a, 0.5L);
        if ((LN2 - a * ps - a1 * I(S0) - l2 * I(S0) * I(S0)).b > tgt) return false;
    }
    for (int sg = -1; sg <= 1; sg += 2)
        for (const Cell& c : tab) if (!below(c, sg > 0 ? l : -l, sg > 0 ? l1 : -l1, l2, tgt, 0)) return false;
    return true;
}
static I lncosh(double l) {                                         // ln cosh(l/2)
    R x = fabsl((R)l) / 2;
    if (x < 0.5L) {
        I sh(0), t(x), xx = I(x) * I(x);
        for (int j = 1; j < 14; j++) { sh = sh + t; t = t * xx / I((R)(2 * j) * (2 * j + 1)); }
        sh.b = up(sh.b + 2 * t.b);
        return l1p(sh * sh) / I(PLANT == 11 ? 2.00001L : 2);
    }
    return lg((ex(I(x)) + ex(I(-x))) / I(2));
}

// ---------- 3. Small mean: M*(v), such that m^2 <= M*(v) is proved by a valid pair ----------
static FILE* pairs = 0;
static double X0, x_end;                                            // the range of x = ln v
static const double DX = 1. / 8192;
static long nf;
static std::vector<std::vector<R>> low;                             // low[0][i] = M* on the i-th cell; low[j]: minima over 2^j cells
static R edge(double x) { return (R)exp(x); }                       // the double exp(x) itself is the edge, as an exact number
// Lemma 4: M* = B*(v)(1 + 1/(K-1) - a_0(v)) - v. Ends on [va,vb]: g/kappa - v at va, 1/mu - 1 at vb, a_0 at va, v at vb.
static R lemma4(R va, const Pt& A, R vb, const Pt& B) {
    I a0 = A.E * A.a / A.mu, num = A.g * PI / A.k - I(va), den = I(1) / B.mu - I(1), Bs = num / (den * den);
    if (PLANT == 9) Bs = Bs * I(1.01L);
    return (I(Bs.a) * (I(1) + I(1) / (I(KR) - I(1)) - I(a0.b)) - I(vb)).a;
}
static void small_mean() {
    nf = (long)ceil((x_end - X0) / DX);
    std::vector<R> b(nf);
    Pt A = pt(I(edge(X0)));
    for (long i = 0; i < nf; i++) {
        R va = edge(X0 + i * DX), vb = edge(X0 + (i + 1) * DX), tenth = va * 0.1L * 0.999999L;      // Lemma 7: m^2 <= v/10 for v >= 8
        Pt B = pt(I(vb));
        b[i] = vb <= 8 ? lemma4(va, A, vb, B) : va >= 8 ? tenth : std::min(lemma4(va, A, 8, pt(I(8))), tenth);
        A = B;
    }
    low.push_back(b);
}
// Better pairs (al, be) for 0.0015 <= v <= 0.07. Valid on [u1,u2] x [v1,v2] if
//   A(u2,v2) (al/u2 + be) mu(v1)^2/k(v1) > B(u1,v1)^2,  A = int_0^1 (1-x)(-k')(v+x(u-v)) dx, B = int_0^1 nu(v+x(u-v)) dx.
static long pair_cells = 0;
static bool pair_ok(R u1, R u2, R v1, R v2, I al, I be) {
    static R cu1 = -1, cu2 = -1, cv1 = -1, cv2 = -1;
    static Pt U1, U2, V1, V2;
    if (cu1 != u1) { U1 = pt(I(u1)); cu1 = u1; }
    if (cu2 != u2) { U2 = pt(I(u2)); cu2 = u2; }
    if (cv1 != v1) { V1 = pt(I(v1)); cv1 = v1; }
    if (cv2 != v2) { V2 = pt(I(v2)); cv2 = v2; }
    R A, B;
    I d2 = I(u2) - I(v2), d1 = I(u1) - I(v1);
    if (fabsl(u2 - v2) < 1e-5L) A = (u2 > v2 ? U2.mk.a : V2.mk.a) / 2 * (1 - 1e-18L);
    else A = ((PI * (V2.g - U2.g) + V2.k * d2) / (d2 * d2)).a;
    if (fabsl(u1 - v1) < 1e-5L) B = u1 < v1 ? U1.nu.b : V1.nu.b;
    else B = ((V1.mu - U1.mu) / d1).b;
    if (PLANT == 8) B = V2.nu.a;
    return ((I(A) * (al / I(u2) + be) * V1.mu * V1.mu / V1.k) - I(B) * I(B)).a > 0;
}
static bool pair_go(R u1, R u2, R v1, R v2, I al, I be, int d) {
    pair_cells++;
    if (pair_ok(u1, u2, v1, v2, al, be)) return true;
    if (d > 16) return false;
    if (u2 - u1 >= (v2 - v1) / 2) { R m = (u1 + u2) / 2; return pair_go(u1, m, v1, v2, al, be, d + 1) && pair_go(m, u2, v1, v2, al, be, d + 1); }
    R m = (v1 + v2) / 2;
    return pair_go(u1, u2, v1, m, al, be, d + 1) && pair_go(u1, u2, m, v2, al, be, d + 1);
}
static double ratio(R u, R v) {                                     // kappa rho^2 / D at u, for the choice only
    Pt U = pt(I(u)), V = pt(I(v));
    double A = (double)(((PI * (V.g - U.g) + V.k * I(u - v)) / (I(u - v) * I(u - v))).a), B = (double)((V.mu - U.mu) / I(u - v)).a;
    return (double)u * B * B * (double)V.k.a / ((double)(V.mu.a * V.mu.a) * A);
}
static bool better_pairs() {
    long good = 0;
    std::vector<R>& b = low[0];
    for (long i0 = std::max(0L, (long)ceil((log(0.0015) - X0) / DX)); i0 + 128 < nf && X0 + i0 * DX < log(0.07); i0 += 128) {
        R va = edge(X0 + i0 * DX), vb = edge(X0 + (i0 + 128) * DX);
        double vc = (double)(va + vb) / 2, wp = ratio(vc + 1e-3, vc), wm = ratio(vc - 1e-3, vc), be = (wp - wm) / 2e-3, w = (wp + wm) / 2;
        Pt z = pt(I((R)vc));
        double sl = 1 + 1 / (K - 1) - (double)(z.E.a * z.a.a / z.mu.a) - w, al = w + .2 * sl - be * vc;
        if (!(al > 0) || !(sl > 0)) continue;
        I ia((R)al), ib((R)be);
        double U = ceil((1 - al) / be) + 1;                         // for u >= U: al + be u >= 1, and Lemma 2 is enough
        if (!(al > 0 && be > 0 && (ia + ib * I((R)U)).a >= 1)) continue;
        bool ok = true;
        for (double u = 0; u < U && ok;) { double s = u < .25 ? 1. / 256 : u < 1 ? 1. / 64 : 1. / 16; ok = pair_go(u, u + s, va, vb, ia, ib, 0); u += s; }
        if (!ok) continue;
        good++;
        if (pairs) fprintf(pairs, "%ld %a %a\n", i0, al, be);
        for (long i = i0; i < i0 + 128; i++) {                      // M* = (1 + 1/(K-1) - a_0(v) - al)/be - v; a_0 at v1, v at v2
            R v1 = edge(X0 + i * DX), v2 = edge(X0 + (i + 1) * DX);
            Pt q = pt(I(v1));
            I a0 = q.E * q.a / q.mu;
            b[i] = std::max(b[i], ((I(1) + I(1) / (I(KR) - I(1)) - I(a0.b) - ia) / ib - I(v2)).a);
        }
    }
    R mr = 9;
    double at = 0;
    for (long i = 0; i < nf; i++) { R v = edge(X0 + i * DX); if (b[i] / v < mr) { mr = b[i] / v; at = (double)v; } }
    printf("small mean: %ld better pairs, %ld cells; min M*(v)/v = %.5Lg at v = %.5g\n", good, pair_cells, mr, at);
    return mr > 0;
}
static void minima() {
    for (int l = 1; (1L << l) <= nf; l++) {
        std::vector<R> c(nf - (1L << l) + 1);
        for (size_t i = 0; i < c.size(); i++) c[i] = std::min(low[l - 1][i], low[l - 1][i + (1L << (l - 1))]);
        low.push_back(c);
    }
}
static double low_on(double x1, double x2) {                        // min of M* over [x1,x2]
    long i = std::max(0L, (long)floor((x1 - X0) / DX + 1e-9)), j = std::min(nf, (long)ceil((x2 - X0) / DX - 1e-9));
    if (j <= i) j = i + 1;
    int l = 0;
    while ((1L << (l + 1)) <= j - i) l++;
    return (double)std::min(low[l][i], low[l][j - (1L << l)]);
}

// ---------- 4. m >= 15: P(Y=0) <= v/(v+4m^2/9) + Phi(-m/3) = d < 1/2 and h(d) < g(v), for m^2/K <= v ----------
static bool large_mean() {
    I tail = ex(-(I(MB) * I(MB) / I(18))) / (SQ2PI * I(MB) / I(3));
    R least = 9;
    for (double x = X0; x < x_end; x += 1. / 256) {
        R v1 = edge(x), v2 = edge(x + 1. / 256);
        if ((I(v2) * I(KR)).b < MB * MB) continue;
        R d = (I(v2) / (I(v2) + I(4) * I(MB) * I(MB) / I(9)) + tail).b;
        if (!(d < 0.5L)) return false;
        I h = -(I(d) * lg(I(d))) - (I(1) - I(d)) * lg(I(1) - I(d));
        least = std::min(least, (pt(I(v1)).g / h).a);
    }
    printf("m >= 15: min g(v)/h(d) = %.4Lg\n", least);
    return least > 1;
}

// ---------- 5. The rectangles [v1,v2] x [m1,m2], in x = ln v and y = ln m ----------
static long nrect = 0, nskip = 0, nproved = 0, every = 0;
static int depth = 0;
static FILE *out = 0, *leaves = 0;
// A record: the edges in ln v and ln m as integers in units of 2^-22, then l, l1, l2; or, for a box outside the region, type, 0, -1.
static void record(int type, double x1, double x2, double y1, double y2, double l, double l1, double l2) {
    int32_t z[4];
    double e[4] = {x1, x2, y1, y2}, b[3] = {l, l1, l2};
    for (int i = 0; i < 4; i++) {
        double q = ldexp(e[i], 22);
        if (q != floor(q) || fabs(q) > 2e9) { printf("FAIL edge is not a multiple of 2^-22\n"); exit(1); }
        z[i] = (int32_t)q;
    }
    if (type) { b[0] = type; b[1] = 0; b[2] = -1; }
    fwrite(z, 4, 4, leaves); fwrite(b, 8, 3, leaves);
}
static bool prove(double x1, double x2, double y1, double y2, bool& halve_v) {
    double vc = exp((x1 + x2) / 2), mc = exp((y1 + y2) / 2);
    Triple t = best(vc, mc);
    halve_v = x2 - x1 >= y2 - y1;
    if (!t.ok) return false;
    R v1 = edge(x1), v2 = edge(x2), m1 = edge(y1), m2 = edge(y2);
    {   // which side costs more (double precision, only for the choice of the cut)
        auto q = [&](double m) { return t.l1 * m + t.l2 * T * m * m; };
        double ev = dG(sqrt(vc)) - t.l2 * vc - std::min(dG(sqrt((double)v1)) - t.l2 * (double)v1, dG(sqrt((double)v2)) - t.l2 * (double)v2);
        halve_v = ev > std::max(q((double)m1), q((double)m2)) - q(mc);
    }
    I l1((R)t.l1), l2((R)t.l2);
    static R cv1 = -1, cv2 = -1;
    static I g1, g2;
    if (cv1 != v1) { g1 = pt(I(v1)).g; cv1 = v1; }
    if (cv2 != v2) { g2 = pt(I(v2)).g; cv2 = v2; }
    R lhs = std::min((g1 - l2 * I(v1)).a, (g2 - l2 * I(v2)).a);
    R rhs = std::max((l1 * I(m1) + l2 * TT * I(m1) * I(m1)).b, (l1 * I(m2) + l2 * TT * I(m2) * I(m2)).b);
    if (PLANT == 7) lhs = (g2 - l2 * I(v2)).a;
    R tgt = ((I(lhs) - I(rhs)) - lncosh(t.l)).a;
    if (!max_below(t, tgt)) return false;
    if (leaves) record(0, x1, x2, y1, y2, t.l, t.l1, t.l2);
    if (nproved++, every && nproved % every == 1 % every)
        fprintf(out, "%.17g %.17g %.17g %.17g %.17g %.17g %.17g %.17g\n", K, (double)v1, (double)v2, (double)m1, (double)m2, t.l, t.l1, t.l2);
    return true;
}
static void go(double x1, double x2, double y1, double y2, int d) {
    double m1 = exp(y1), m2 = exp(y2), v1 = exp(x1), v2 = exp(x2);
    int outside = m2 * m2 * (1 + 1e-12) <= low_on(x1, x2) ? 1 : m1 >= (double)MB ? 3 : m1 * m1 * (1 - 1e-12) >= K * v2 ? 2 : 0;
    if (outside) { nskip++; if (leaves) record(outside, x1, x2, y1, y2, 0, 0, 0); return; }
    depth = std::max(depth, d);
    nrect++;
    bool halve_v;
    if (prove(x1, x2, y1, y2, halve_v)) return;
    if (d > 60) { printf("FAIL K=%.0f at v = %.8g, m = %.8g\n", K, v1, m1); exit(1); }
    if (halve_v) { double c = (x1 + x2) / 2; go(x1, c, y1, y2, d + 1); go(c, x2, y1, y2, d + 1); }
    else { double c = (y1 + y2) / 2; go(x1, x2, y1, c, d + 1); go(x1, x2, c, y2, d + 1); }
}
static void set_range() {
    double v0 = std::min(0.02, 8 / (K * (K + 1)));                  // for v <= v0: B* >= 18 (-k'(v0)) mu(v0)^2 >= 8, and K v <= M*(v)
    Pt z = pt(I((R)v0));
    I b = I(18) * I(z.mk.a) * z.mu * z.mu;
    if (!(b.a >= 8)) { printf("FAIL at the left end\n"); exit(1); }
    X0 = floor(log(v0 * .999) * 8) / 8;
    for (x_end = X0;; x_end += 1. / 64) {                           // a_0 <= 1/K at the right end; a_0 decreases
        Pt q = pt(I((R)exp(x_end)));
        if (exp(x_end) > 1 && ((q.E * q.a / q.mu) * I(KR)).b <= 1) break;
    }
    printf("K=%.0f: B* >= %.4Lf for v <= %.3g; rectangles for %.3g <= v <= %.5g\n", K, b.a, v0, exp(X0), exp(x_end));
}

static double rnd() { static unsigned long s = 7; s = (s * 1103515245UL + 12345UL) & 0x7fffffffUL; return s / 2147483648.; }
static void values() {
    for (int i = 0; i < 300; i++) {
        double p = exp(-12 + 18 * rnd());
        Pt z = pt(I((R)p));
        printf("P %.17g", p);
        for (I q : {z.mu, z.nu, z.k, z.mk, z.g, z.ps}) printf(" %.21Lg %.21Lg", q.a, q.b);
        puts("");
    }
    for (const Cell& c : tab) printf("C %.21Lg %.21Lg %.21Lg %.21Lg %.21Lg\n", c.s1 + (c.s2 - c.s1) * (R)rnd(), c.G2.a, c.G2.b, c.sph.a, c.sph.b);
    for (int i = 0; i < 40; i++) { double l = exp(-8 + 11 * rnd()); I q = lncosh(l); printf("L %.17g %.21Lg %.21Lg\n", l, q.a, q.b); }
    K = KR = 102328;
    set_range(); small_mean();
    for (int i = 0; i < 60; i++) { long j = (long)(rnd() * nf * .97); double v = (double)edge(X0 + j * DX); if (v < 7.9) printf("M %.17g %.17g %.21Lg\n", v, (double)edge(X0 + (j + 1) * DX), low[0][j]); }
}
int main(int n, char** a) {
    SQ2PI = sq(I(2) * PI);
    table();
    if (n < 2) return 2;
    if (!strcmp(a[1], "values")) { values(); return 0; }
    clock_t t0 = clock();
    K = atof(a[1]); KR = K; T = 1 - 1 / K;
    if (!(K >= 2 && K < 1e15 && K == floor(K))) return 2;
    TT = PLANT == 5 ? I(1) + I(1) / I(KR) : I(1) - I(1) / I(PLANT == 10 ? KR + 1 : KR);
    if (n == 5 && !strcmp(a[4], "list")) {
        leaves = fopen("leaves.bin", "wb"); pairs = fopen("pairs.txt", "w");
        if (!leaves || !pairs) return 2;
    }
    if (n > 5) { every = atol(a[4]); out = fopen(a[5], "w"); if (!out) return 2; }
    set_range(); small_mean();
    if (!better_pairs()) { printf("FAIL no room at m = 0\n"); return 1; }
    minima();
    if (!large_mean()) { printf("FAIL for m >= 15\n"); return 1; }
    double xa = n > 3 ? std::max(X0, atof(a[2])) : X0, xb = n > 3 ? std::min(x_end, atof(a[3])) : x_end;
    for (double x = X0; x < xb; x += .125) {
        double x2 = std::min(x + .125, x_end);
        if (x2 <= xa) continue;
        double top = .5 * (x2 + log(K)) + 1e-9, y = floor(.5 * log(low_on(x, x2) * .999) * 8) / 8;
        for (; y < top; y += .125) go(x, x2, y, y + .125, 0);
        if ((long)round((x - X0) * 8) % 32 == 31) { printf("  done up to v = %.4g, rectangles tried %ld\n", exp(x2), nrect); fflush(stdout); }
    }
    printf("CERTIFIED K=%.0f for %s: rectangles tried %ld, proved %ld, outside the region %ld, depth %d\n",
           K, xa > X0 || xb < x_end ? "a part of the range" : "the full range", nrect, nproved, nskip, depth);
    fprintf(stderr, "%.0f seconds\n", (double)(clock() - t0) / CLOCKS_PER_SEC);
    if (out) fclose(out);
    if (leaves) { fclose(leaves); fclose(pairs); }
}
