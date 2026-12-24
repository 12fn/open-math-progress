// The largest inner pentagon for every ratio k: the computer part of MAXIMUM.md (Section 4 there says what is checked and why).
// Interval arithmetic with directed rounding, first derivatives, branch and bound. C++11, no libraries, one thread.
//   g++ -O2 -frounding-math -ffp-contract=off -o maximum maximum.cpp && ./maximum        (all parts)
//   ./maximum A | gap1 | B | gap2 | C1 | C2 | errors                                      (one part)
// Variables: x0 = alpha, x1 = beta, x2 = p, x3 = q (areas of ears) and x4 = r, with t = r(2-r)^2 = k/(k+1).
#include <cfenv>
#include <cmath>
#include <cstdio>
#include <cstring>
#include <ctime>
#include <vector>
using std::vector;

// ---------- intervals: the rounding mode is "up" during the whole run; an interval [a, b] is kept as m = -a and h = b ----------
struct I {
    double m, h;
    I() : m(0), h(0) {}
    I(double x) : m(-x), h(x) {}
    I(double a, double b) : m(-a), h(b) {}
    double lo() const { return -m; }
};
static inline double mx(double a, double b) { return a > b ? a : b; }
static inline double mn(double a, double b) { return a < b ? a : b; }
static inline I raw(double m, double h) { I c; c.m = m; c.h = h; return c; }
static inline I operator+(I a, I b) { return raw(a.m + b.m, a.h + b.h); }
static inline I operator-(I a) { return raw(a.h, a.m); }
static inline I operator-(I a, I b) { return raw(a.m + b.h, a.h + b.m); }
static inline I operator*(I a, I b) {
    double p = -a.m, q = a.h, u = -b.m, v = b.h;
    return raw(mx(mx((-p) * u, (-p) * v), mx((-q) * u, (-q) * v)), mx(mx(p * u, p * v), mx(q * u, q * v)));
}
static inline I inv(I a) { return raw((-1.0) / a.h, 1.0 / a.lo()); }          // only for a.lo() > 0

// ---------- an interval together with intervals for the five partial derivatives ----------
struct J { I v, d[5]; };
static inline J con(I c) { J a; a.v = c; return a; }
static inline J operator+(const J &a, const J &b) { J c; c.v = a.v + b.v; for (int i = 0; i < 5; i++) c.d[i] = a.d[i] + b.d[i]; return c; }
static inline J operator-(const J &a, const J &b) { J c; c.v = a.v - b.v; for (int i = 0; i < 5; i++) c.d[i] = a.d[i] - b.d[i]; return c; }
static inline J operator*(const J &a, const J &b) { J c; c.v = a.v * b.v; for (int i = 0; i < 5; i++) c.d[i] = a.d[i] * b.v + a.v * b.d[i]; return c; }
static inline J inv(const J &a) { J c; c.v = inv(a.v); I s = -(c.v * c.v); for (int i = 0; i < 5; i++) c.d[i] = a.d[i] * s; return c; }
static inline bool positive(const J &a) { return a.v.lo() > 0; }

// ---------- the same with first and second derivatives in alpha, beta, p, q; the entries are again of type J ----------
struct H { J v, g[4], h[4][4]; };
static H con(const J &c) { H a; a.v = c; return a; }
static H operator+(const H &a, const H &b) { H c; c.v = a.v + b.v; for (int i = 0; i < 4; i++) { c.g[i] = a.g[i] + b.g[i]; for (int j = i; j < 4; j++) c.h[i][j] = a.h[i][j] + b.h[i][j]; } return c; }
static H operator-(const H &a, const H &b) { H c; c.v = a.v - b.v; for (int i = 0; i < 4; i++) { c.g[i] = a.g[i] - b.g[i]; for (int j = i; j < 4; j++) c.h[i][j] = a.h[i][j] - b.h[i][j]; } return c; }
static H operator*(const H &a, const H &b) { H c; c.v = a.v * b.v; for (int i = 0; i < 4; i++) { c.g[i] = a.g[i] * b.v + a.v * b.g[i]; for (int j = i; j < 4; j++) c.h[i][j] = a.h[i][j] * b.v + a.v * b.h[i][j] + a.g[i] * b.g[j] + a.g[j] * b.g[i]; } return c; }
static H inv(const H &a) {
    H c; c.v = inv(a.v); J s = c.v * c.v, s3 = s * c.v * con(I(2)), z = con(I(0));
    for (int i = 0; i < 4; i++) { c.g[i] = z - a.g[i] * s; for (int j = i; j < 4; j++) c.h[i][j] = a.g[i] * a.g[j] * s3 - a.h[i][j] * s; }
    return c;
}
static inline bool positive(const H &a) { return a.v.v.lo() > 0; }

// ---------- f of MAXIMUM.md, formula (7), for any of these types ----------
static J tof(const J &r) { J u = con(I(2)) - r; return r * u * u; }
static H tof(const H &r) { H u = con(con(I(2))) - r; return r * u * u; }
static inline J one_(const J &) { return con(I(1)); }
static inline H one_(const H &) { return con(con(I(1))); }
// false if a denominator is not surely positive on the whole box
template <class T> static bool value(const T &al, const T &be, const T &p, const T &q, const T &t, T &f) {
    T one = one_(al), den = one - al - be;
    if (!positive(den)) return false;
    T e = ((one - p) * (one - q) - al * (one - q) - be * (one - p)) * inv(den), w = one - t, tw = t * w, tt = t * t;
    const T *a[5] = {&al, &e, &be, &p, &q};
    f = one - one;
    for (int j = 0; j < 5; j++) {
        const T &x = *a[j], &y = *a[(j + 1) % 5], &z = *a[(j + 3) % 5];
        T N = t * (one - z) + w * x - tw * y;
        if (!positive(N)) return false;
        f = f + x * y * (tt * inv(N) - one);
    }
    return true;
}

// ---------- what f is compared with ----------
enum { PAPER, REGULAR, FIXED };
struct Task {
    int with;            // PAPER: m(t) = r^2(1-r);  REGULAR: the value of the regular pentagon;  FIXED: the pentagon fix
    double fix[4];       // alpha, beta, p, q
    double cube;         // REGULAR: half side of the cube around the regular pentagon in which f is concave
    bool hole;           // leave out the box holeL, holeH (treated separately)
    double holeL[4], holeH[4];
    bool wide;           // planted errors only: go through the boxes breadth first
    double factor;       // planted errors only: PAPER compares with factor * m(t); otherwise 1
};
static const double S5L = 2.236067977499789, S5H = 2.23606797749979;          // 5 lies between their squares, tested in main
static I star() { return (I(5) - I(S5L, S5H)) * inv(I(10)); }                    // (5 - sqrt 5)/10, the ear of the regular pentagon
static J target(const Task &T, const J &r, const J &t) {
    J one = con(I(1));
    if (T.with == PAPER) return r * r * (one - r) * con(I(T.factor));
    if (T.with == FIXED) { J f; if (!value(con(I(T.fix[0])), con(I(T.fix[1])), con(I(T.fix[2])), con(I(T.fix[3])), t, f)) f.v = I(-INFINITY, INFINITY); return f; }
    J phi = con((I(1) + I(S5L, S5H)) * I(0.5)), w = one - t, u = t + phi * w;
    return (u * u * inv((phi + one) * ((phi + one) * t + w * w)) - w) * inv(t);
}

struct Box { double l[5], h[5]; };
static bool whole(const Task &T, const Box &B, J &g) {                           // g = f - target, valid on the whole box
    J x[5], f;
    for (int i = 0; i < 5; i++) { x[i].v = I(B.l[i], B.h[i]); x[i].d[i] = I(1); }
    J t = tof(x[4]);
    if (!value(x[0], x[1], x[2], x[3], t, f)) return false;
    g = f - target(T, x[4], t);
    return true;
}
static double down(double a, double b) { return -((-a) - b); }                   // a + b rounded down
static I corner(const double *x) {                                               // e as a function of alpha, beta, p, q
    I one(1);
    return ((one - I(x[2])) * (one - I(x[3])) - I(x[0]) * (one - I(x[3])) - I(x[1]) * (one - I(x[2]))) * inv(one - I(x[0]) - I(x[1]));
}
// The same, but valid only for the points of the box that lie in the region K of MAXIMUM.md.
// 0: the box has no point of K;  1: g and ub are set;  2: only the upper bound ub of g is set
static int inside(const Task &T, const Box &B, J &g, double &ub) {
    if (B.l[0] > B.h[3] || B.l[1] > B.h[2] || down(B.l[0], B.l[1]) > 0.8000001 || down(B.l[0], B.l[2]) > 1 || down(B.l[1], B.l[3]) > 1) return 0;
    double eh = corner(B.l).h, el = 0;                                           // e decreases in each variable on K
    if (eh < 0) return 0;
    eh = mn(eh, 1);
    if (B.h[0] + B.h[1] < 1 && B.h[1] + B.h[3] <= 1 && B.h[0] + B.h[2] <= 1) el = mx(0, corner(B.h).lo());
    if (el > eh || down(B.l[0], B.l[1]) > eh + B.h[2] || down(B.l[0], B.l[1]) > eh + B.h[3]) return 0;
    J x[5], one = con(I(1)), e;
    for (int i = 0; i < 5; i++) { x[i].v = I(B.l[i], B.h[i]); x[i].d[i] = I(1); }
    J den = one - x[0] - x[1];
    bool smooth = positive(den);
    if (smooth) e = ((one - x[2]) * (one - x[3]) - x[0] * (one - x[3]) - x[1] * (one - x[2])) * inv(den);
    e.v = smooth ? raw(mn(e.v.m, -el), mn(e.v.h, eh)) : I(el, eh);
    if (e.v.lo() > e.v.h) return 0;
    J t = tof(x[4]), w = one - t, tw = t * w, tt = t * t, f;
    const J *a[5] = {&x[0], &e, &x[1], &x[2], &x[3]};
    ub = 0;
    for (int j = 0; j < 5; j++) {
        const J &u = *a[j], &v = *a[(j + 1) % 5], &z = *a[(j + 3) % 5];
        double least = mn(u.v.h, v.v.h);                                         // each term is at most a_j and at most a_{j+1}
        J N = t * (one - z) + w * u - tw * v;
        double low = (tt.v * (I(1) - z.v)).lo();                                 // N_j >= t^2 (1 - a_{j+3}) on K
        if (N.v.lo() < low) N.v.m = -low;
        if (!positive(N)) { smooth = false; ub += least; continue; }
        J c = u * v * (tt * inv(N) - one);
        ub += mn(least, c.v.h);
        f = f + c;
    }
    J goal = target(T, x[4], t);
    ub += goal.v.m;
    g = f - goal;
    return smooth ? 1 : 2;
}

// ---------- the regular pentagon: f is concave on the cube, so f <= f(regular) there ----------
static bool hessian(const I *z, H &f) {
    H x[4]; J r; r.v = z[4]; r.d[4] = I(1);
    for (int i = 0; i < 4; i++) { J u; u.v = z[i]; u.d[i] = I(1); x[i] = con(u); x[i].g[i] = con(I(1)); }
    return value(x[0], x[1], x[2], x[3], tof(con(r)), f);
}
static bool negative(const Box &B) {                                             // Hessian negative definite on this box?
    I z[5], c[5], M[4][4]; H F, G; double mid[4][4], L[4][4] = {}, C[4][4] = {};
    for (int i = 0; i < 5; i++) { z[i] = i < 4 ? star() + I(B.l[i], B.h[i]) : I(B.l[4], B.h[4]); c[i] = I(0.5 * (z[i].lo() + z[i].h)); }
    if (!hessian(z, F) || !hessian(c, G)) return false;
    for (int i = 0; i < 4; i++) for (int j = i; j < 4; j++) {                    // mean value form for each entry
        I s = G.h[i][j].v;
        for (int k = 0; k < 5; k++) s = s + F.h[i][j].d[k] * (z[k] - c[k]);
        M[i][j] = M[j][i] = -s; mid[i][j] = mid[j][i] = 0.5 * (M[i][j].lo() + M[i][j].h);
    }
    for (int i = 0; i < 4; i++) for (int j = 0; j <= i; j++) {                   // Cholesky factor L of the midpoint, C about its inverse
        double s = mid[i][j];
        for (int k = 0; k < j; k++) s -= L[i][k] * L[j][k];
        if (i == j && !(s > 0)) return false;
        L[i][j] = i == j ? sqrt(s) : s / L[j][j];
    }
    for (int j = 0; j < 4; j++) for (int i = j; i < 4; i++) {
        double s = i == j;
        for (int k = j; k < i; k++) s -= L[i][k] * C[k][j];
        C[i][j] = s / L[i][i];
    }
    for (int i = 0; i < 4; i++) {                                                // C(-Hessian)C^T strictly diagonally dominant
        double dia = 0, off = 0;
        if (!(C[i][i] > 0)) return false;
        for (int j = 0; j < 4; j++) {
            I s(0);
            for (int k = 0; k < 4; k++) for (int l = 0; l < 4; l++) s = s + I(C[i][k]) * I(C[j][l]) * M[k][l];
            if (i == j) dia = s.lo(); else off += mx(s.h, s.m);
        }
        if (!(dia > off)) return false;
    }
    return true;
}
static long cubes;
static bool concave(Box B, int depth, double dr) {
    cubes++;
    if (negative(B)) return true;
    if (!depth) return false;
    int w = 0; double best = 0;
    for (int i = 0; i < 5; i++) { double s = (B.h[i] - B.l[i]) * (i < 4 ? 1 : dr); if (s > best) { best = s; w = i; } }
    double m = 0.5 * (B.l[w] + B.h[w]); Box D = B; B.h[w] = m; D.l[w] = m;
    return concave(B, depth - 1, dr) && concave(D, depth - 1, dr);
}

// ---------- branch and bound ----------
enum { PROVED, REFUTED, GAVE_UP };
static const char *names[] = {"proved", "REFUTED", "GAVE UP"};
static bool contained(const Box &B, const double *l, const double *h) { for (int i = 0; i < 4; i++) if (B.l[i] < l[i] || B.h[i] > h[i]) return false; return true; }
static bool ears(const double *x) {                                              // surely the ears of a pentagon, for the refutations
    double e = corner(x).lo();
    return x[0] + x[1] < 1 && e >= 0 && x[0] + x[2] <= 1 && x[1] + x[3] <= 1;
}
static long boxes, limit_ = 200000000;
static int prove(const Task &T, double r0, double r1) {
    double nl[4], nh[4];
    if (T.with == REGULAR && T.cube > 0) {
        Box B; for (int i = 0; i < 4; i++) { B.l[i] = -T.cube; B.h[i] = T.cube; nl[i] = star().h - T.cube; nh[i] = down(star().lo(), T.cube); }
        B.l[4] = r0; B.h[4] = r1;
        if (!concave(B, 60, 20)) return GAVE_UP;
    }
    vector<Box> todo; Box B; double top[4] = {.8, .8, 1, 1}; long start = boxes;
    for (int i = 0; i < 4; i++) { B.l[i] = 0; B.h[i] = top[i]; }
    B.l[4] = r0; B.h[4] = r1; todo.push_back(B);
    size_t head = 0;
    while (head < todo.size()) {
        if (T.wide) B = todo[head++]; else { B = todo.back(); todo.pop_back(); }
        if (++boxes - start > limit_) return GAVE_UP;
        if (T.with != FIXED && T.factor == 1 && B.h[0] == 0 && B.h[1] == 0) continue;  // two ears are 0: done by hand
        if (T.with == FIXED && B.h[1] == 0) continue;                            // one ear is 0: allowed
        if (T.with == REGULAR && T.cube > 0 && contained(B, nl, nh)) continue;   // f is concave there
        if (T.hole && contained(B, T.holeL, T.holeH)) continue;
        J g; double ub, wt[5]; int s = inside(T, B, g, ub);
        if (s == 0 || (s != 0 && ub < 0)) continue;
        bool have = false;
        if (s == 1) {
            bool cut = false;
            for (int i = T.with == FIXED; i < 2 && !cut; i++) if (B.h[i] > 0 && g.d[i].h < 0) {
                cut = true;                                                      // no maximum here unless this ear is 0
                if (B.l[i] == 0) { B.h[i] = 0; todo.push_back(B); }
            }
            if (cut) continue;
            Box C; J c, a;
            for (int i = 0; i < 5; i++) C.l[i] = C.h[i] = 0.5 * (B.l[i] + B.h[i]);
            if (whole(T, C, c) && whole(T, B, a)) {                              // mean value form
                double bound = c.v.h; have = true;
                for (int i = 0; i < 5; i++) { wt[i] = mx(a.d[i].h, a.d[i].m) * mx(B.h[i] - C.l[i], C.l[i] - B.l[i]); bound += wt[i]; }
                if (bound < 0) continue;
                if (c.v.lo() > 0 && ears(C.l)) return REFUTED;
            }
        }
        if (!have) for (int i = 0; i < 5; i++) wt[i] = (B.h[i] - B.l[i]) * (i < 4 ? 1 : 0.1);
        int w = 0;
        for (int i = 1; i < 5; i++) if (wt[i] > wt[w]) w = i;
        double m = 0.5 * (B.l[w] + B.h[w]);
        if (!(B.h[w] - B.l[w] > 1e-10)) return GAVE_UP;
        Box D = B; B.h[w] = m; D.l[w] = m; todo.push_back(D); todo.push_back(B);
    }
    return PROVED;
}
// signs of derivatives of g on a box, by subdivision: want[i] = +1, -1 or 0 (nothing asked)
static bool signs(const Task &T, const Box &B, const int *want, int depth) {
    J g; bool ok = whole(T, B, g);
    for (int i = 0; ok && i < 5; i++) if ((want[i] > 0 && !(g.d[i].lo() > 0)) || (want[i] < 0 && !(g.d[i].h < 0))) ok = false;
    if (ok) return true;
    if (!depth) return false;
    int w = 0; for (int i = 1; i < 4; i++) if (B.h[i] - B.l[i] > B.h[w] - B.l[w]) w = i;
    Box C = B, D = B; C.h[w] = D.l[w] = 0.5 * (B.l[w] + B.h[w]);
    return signs(T, C, want, depth - 1) && signs(T, D, want, depth - 1);
}
static bool member(const double *x) {                                            // is this a point of K? all roundings are on the safe side
    double e = corner(x).lo(), s = x[0] + x[1];
    return x[0] >= 0 && x[1] >= 0 && e >= 0 && s <= 0.79 && x[0] <= x[3] && x[1] <= x[2] && x[0] + x[2] <= 1 && x[1] + x[3] <= 1
           && s <= down(e, x[2]) && s <= down(e, x[3]);
}
// is the fixed pentagon a point of K and better than another target for all r in the piece?
static bool better(const Task &T, int with, double r0, double r1) {
    if (!member(T.fix)) return false;
    Task U = T; U.with = with; U.factor = 1; Box B, C;
    for (int i = 0; i < 4; i++) B.l[i] = B.h[i] = C.l[i] = C.h[i] = T.fix[i];
    B.l[4] = r0; B.h[4] = r1; C.l[4] = C.h[4] = 0.5 * (r0 + r1);
    J b, c;
    return whole(U, B, b) && whole(U, C, c) && (c.v + b.d[4] * (I(r0, r1) - I(C.l[4]))).lo() > 0;
}
// a good pentagon with beta = 0, by ordinary floating point search (a guess, nothing depends on it being the best)
static void guess(double r, double *x) {
    static double z[3] = {.09, .27, .28};
    double step = .01; Task T = Task(); T.with = PAPER; T.factor = 1;
    double best = -1;
    while (step > 1e-9) {
        bool up = false;
        for (int i = 0; i < 27; i++) {
            double y[3] = {z[0] + step * (i % 3 - 1), z[1] + step * (i / 3 % 3 - 1), z[2] + step * (i / 9 - 1)};
            Box B; J g; B.l[0] = B.h[0] = y[0]; B.l[1] = B.h[1] = 0; B.l[2] = B.h[2] = y[1]; B.l[3] = B.h[3] = y[2]; B.l[4] = B.h[4] = r;
            if (y[0] > 0 && whole(T, B, g) && g.v.h > best) { best = g.v.h; memcpy(z, y, sizeof y); up = true; }
        }
        if (!up) step *= .5;
    }
    x[0] = z[0]; x[1] = 0; x[2] = z[1]; x[3] = z[2];
}

// ---------- the ranges; the ends are multiples of 2^-26 and so exact ----------
static double U(long n) { return n / 67108864.0; }
static const long edge[7] = {835584, 19121466, 19121528, 19393382, 19393439, 22145000, 25633307};
static I kof(double r) { I u = I(2) - I(r), t = I(r) * u * u; return t * inv(I(1) - t); }
static double clock_() { return double(clock()) / CLOCKS_PER_SEC; }

static bool range(const char *name, int with, int from, int pieces, double cube, bool hole) {
    double a = U(edge[from]), b = U(edge[from + 1]), t0 = clock_(); long b0 = boxes; cubes = 0;
    bool last = from == 5;
    printf("%s: r from %.9f to %.9f, k from %.6f to ", name, a, b, kof(a).lo());
    if (last) printf("infinity"); else printf("%.6f", kof(b).h);
    printf("\n"); fflush(stdout);
    long most = (edge[from + 1] - edge[from] + pieces - 1) / pieces, w = from == 4 ? 4096 : most, done = 0;
    for (long n = edge[from]; n < edge[from + 1]; done++) {
        long to = n + w < edge[from + 1] ? n + w : edge[from + 1];
        double r0 = U(n), r1 = U(to);
        Task T = Task(); T.with = with; T.factor = 1; T.hole = hole;
        T.cube = cube;
        if (with == FIXED) {
            guess(0.5 * (r0 + r1), T.fix);
            if (!better(T, PAPER, r0, r1) || !better(T, REGULAR, r0, r1)) {      // try a shorter piece
                if (w == 1) { printf("  the fixed pentagon is not better on [%.9f, %.9f]\n", r0, r1); return false; }
                w /= 2; done--; continue;
            }
        }
        if (hole) {                                                              // the box around the third shape
            double x[4], d[4] = {.02, .02, .02, .02};
            guess(0.5 * (r0 + r1), x);
            for (int j = 0; j < 4; j++) { T.holeL[j] = j == 1 ? 0 : x[j] - d[j]; T.holeH[j] = x[j] + d[j]; }
            Box Z; for (int j = 0; j < 4; j++) { Z.l[j] = T.holeL[j]; Z.h[j] = T.holeH[j]; }
            Z.l[4] = r0; Z.h[4] = r1;
            int want[5] = {0, -1, 0, 0, with == PAPER ? 1 : -1};
            if (!(T.holeL[0] > 0) || !signs(T, Z, want, 40)) { printf("  signs of the derivatives not proved\n"); return false; }
            printf("  box around the third shape: alpha %.4f to %.4f, beta 0 to %.4f, p %.4f to %.4f, q %.4f to %.4f; signs proved\n",
                   Z.l[0], Z.h[0], Z.h[1], Z.l[2], Z.h[2], Z.l[3], Z.h[3]);
        }
        int s = prove(T, r0, r1);
        if (s != PROVED) { printf("  %s on [%.9f, %.9f]\n", names[s], r0, r1); return false; }
        n = to; w = 2 * w < most ? 2 * w : most;
    }
    printf("  proved, %ld pieces, %ld boxes", done, boxes - b0);
    if (cubes) printf(", %ld boxes for the second derivatives", cubes);
    printf("\n");
    fprintf(stderr, "  %s: %.0f seconds\n", name, clock_() - t0);
    return true;
}
static bool planted(const char *what, Task T, double r0, double r1, int expect) {
    T.wide = true;
    int s = prove(T, r0, r1);
    printf("  false claim: %s -> %s\n", what, names[s]);
    return s == expect;
}
static bool errors() {
    printf("planted errors\n");
    Task T = Task(); T.factor = 1; bool ok = true;
    double w = 1.0 / 1048576;
    T.with = PAPER;
    ok &= planted("M(k) is the maximum for k near 5.19", T, U(19134000), U(19134000) + w, REFUTED);
    ok &= planted("M(k) is the maximum for k near 7", T, U(20424000), U(20424000) + w, REFUTED);
    T.factor = 0.99;
    ok &= planted("for k near 1 the bound can be a little smaller than M(k)", T, U(9771000), U(9771000) + w, REFUTED);
    T.factor = 1; T.with = REGULAR; T.cube = 0;
    ok &= planted("the regular pentagon is the best for k near 5.4", T, U(19312000), U(19312000) + w, REFUTED);
    ok &= planted("the regular pentagon is the best for k near 2", T, U(13900000), U(13900000) + w, REFUTED);
    Box B; for (int i = 0; i < 4; i++) { B.l[i] = -.05; B.h[i] = .05; } B.l[4] = U(19400000); B.h[4] = B.l[4] + w;
    bool c = concave(B, 40, 20); ok &= !c;
    printf("  false claim: f is concave on a cube of half side 0.05, k near 5.5 -> %s\n", c ? "proved" : "not proved");
    T.with = FIXED; guess(U(19500000), T.fix); c = better(T, REGULAR, U(19500000), U(19500000) + w); ok &= !c;
    printf("  false claim: the third shape beats the regular pentagon for k near 5.6 -> %s\n", c ? "proved" : "not proved");
    return ok;
}

int main(int argc, char **argv) {
    fesetround(FE_UPWARD);
    volatile double one = 1, three = 3, tenth = .1, tiny = 1e-30;                // is the rounding mode respected by the compiled code?
    I sq = I(tenth) * I(-tenth), th = inv(I(three)), su = I(one) + I(tiny), di = I(one) - I(tiny);
    if (!(sq.lo() < sq.h && th.lo() < th.h && su.lo() == 1 && su.h > 1 && di.lo() < 1 && di.h == 1 && down(one, tiny) == 1 && down(-one, -tiny) < -1)) { printf("no directed rounding\n"); return 2; }
    if (!((I(S5L) * I(S5L)).h <= 5 && (I(S5H) * I(S5H)).lo() >= 5)) { printf("sqrt 5\n"); return 2; }
    if (!((I(U(edge[0])) * (I(2) - I(U(edge[0]))) * (I(2) - I(U(edge[0])))).h < 0.05)) { printf("lower end\n"); return 2; }
    { I r(U(edge[6])), z = (I(1) - r) * (I(1) - I(3) * r + r * r); if (!(z.h < 0)) { printf("upper end\n"); return 2; } }   // 1 - t < 0 there
    const char *p = argc > 1 ? argv[1] : "all"; bool all = !strcmp(p, "all"), ok = true;
    if (all || !strcmp(p, "A")) ok &= range("A, paper", PAPER, 0, 300, 0, false);
    if (all || !strcmp(p, "gap1")) ok &= range("gap 1, paper or third shape", PAPER, 1, 1, 0, true);
    if (all || !strcmp(p, "B")) ok &= range("B, third shape", FIXED, 2, 60, 0, false);
    if (all || !strcmp(p, "gap2")) ok &= range("gap 2, third shape or regular", REGULAR, 3, 1, 0.01, true);
    if (all || !strcmp(p, "C1")) ok &= range("C1, regular", REGULAR, 4, 150, 0.008, false);
    if (all || !strcmp(p, "C2")) ok &= range("C2, regular", REGULAR, 5, 200, 0.01, false);
    if (all || !strcmp(p, "errors")) ok &= errors();
    printf(ok ? "ALL PROVED\n" : "FAILED\n");
    return !ok;
}
