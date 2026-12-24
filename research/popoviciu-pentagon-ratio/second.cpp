// A second program for the computer part of MAXIMUM.md, written to share as little as possible with maximum.cpp.
//   numbers      integers in units of 2^-40, every rounding is explicit and outward; no floating point is trusted
//   region       the middle ear e is the LARGEST ear (maximum.cpp: the two ears beside it have the smallest sum)
//   parameter    t = k/(k+1) (maximum.cpp: r), and m(t) is bounded below by its tangent lines t rho/(2 - rho) - rho^2
//   derivatives  formulas written out for T(x, y, z) = x y (t^2/N - 1) (maximum.cpp: automatic differentiation)
//   regular      f is concave after a multiple of the constraint is subtracted, in all five ears (maximum.cpp: four ears)
//   g++ -O3 -o second second.cpp && ./second              (all parts)
//   ./second A | B | C1 | C2 | C3 | errors                    (one part)
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <vector>
typedef long long L;
typedef __int128 W;
static const int S = 40;
static const L ONE = 1LL << S, HUGE_ = 1LL << 61;                                // about 2 million; larger numbers are cut to "no information"
static bool lost;                                                                // set when a number was cut; then the enclosure is not used
static inline L dn(W x) { if (x < -(W)HUGE_) { lost = true; return -HUGE_; } if (x > (W)HUGE_) { lost = true; return HUGE_; } return (L)x; }
static inline L flo(W x) { return dn(x >> S); }                                  // rounded down
static inline L cei(W x) { return dn(-((-x) >> S)); }                            // rounded up
struct V { L a, b; };                                                            // the interval [a, b]
static inline V mk(L a, L b) { V v; v.a = a; v.b = b; return v; }
static inline V num(L p, L q = 1) { W x = (W)p << S; L f = (L)(x / q); if ((W)f * q > x) f--; return mk(f, (W)f * q == x ? f : f + 1); }
static inline V operator+(V x, V y) { return mk(dn((W)x.a + y.a), dn((W)x.b + y.b)); }
static inline V operator-(V x, V y) { return mk(dn((W)x.a - y.b), dn((W)x.b - y.a)); }
static inline V operator-(V x) { return mk(-x.b, -x.a); }
static inline V operator*(V x, V y) {
    if (x.a >= 0 && y.a >= 0) return mk(flo((W)x.a * y.a), cei((W)x.b * y.b));
    W p = (W)x.a * y.a, q = (W)x.a * y.b, r = (W)x.b * y.a, s = (W)x.b * y.b, lo = p, hi = p;
    if (q < lo) lo = q; if (r < lo) lo = r; if (s < lo) lo = s;
    if (q > hi) hi = q; if (r > hi) hi = r; if (s > hi) hi = s;
    return mk(flo(lo), cei(hi));
}
static inline V over(V x) {                                                      // 1/x, only for x.a > 0
    W n = (W)1 << (2 * S);
    return mk(dn(n / x.b), dn((n + x.a - 1) / x.a));
}
static inline bool bad(V x) { return x.a <= -HUGE_ || x.b >= HUGE_; }
static inline L mag(V x) { return -x.a > x.b ? -x.a : x.b; }
static inline L mi(L a, L b) { return a < b ? a : b; }
static inline L ma(L a, L b) { return a > b ? a : b; }
static V U1, U2;                                                                 // 1 and 2

// ---------- one term T(x, y, z) = x y (t^2/N - 1), N = t(1 - z) + (1 - t)x - t(1 - t)y ----------
struct Term { V v, x, y, z, t; };                                                // value and first derivatives
static bool term(V x, V y, V z, V t, V *cutN, Term &T) {
    V w = U1 - t, tw = t * w, N = t * (U1 - z) + w * x - tw * y;
    if (cutN && N.a < cutN->a) N.a = cutN->a;
    if (N.a <= 0) return false;
    V i = over(N), tt = t * t, u = tt * i, xy = x * y, k = xy * (u * i);         // k = x y t^2 / N^2, so dT/dN = -k
    T.v = xy * (u - U1);
    T.x = y * (u - U1) - k * w;
    T.y = x * (u - U1) + k * tw;
    T.z = k * t;
    T.t = xy * (U2 * t * i) - k * (U1 - z - x - (U1 - U2 * t) * y);
    return true;
}

// ---------- goals ----------
enum { PAPER, REGULAR, FIXED };
struct Goal { int what; double rho; V fix[4]; bool search; double part; };
struct Five { V v[5]; };                                                         // alpha, beta, p, q, t
static V sqrt5() { L a = (L)floor(sqrt(5.0) * (double)ONE) - 1000; while ((W)(a + 1) * (a + 1) <= (W)5 << (2 * S)) a++; return mk(a, a + 1); }
static V PHI;
static bool total(const Five &X, bool clip, V e, V &f, V *d);
static bool goal(const Goal &G, V t, V &g, V &gt) {                              // value and derivative in t
    if (G.what == PAPER) {                                                       // the tangent line at rho = rational number near r(t)
        L r = (L)(G.rho * (double)ONE); V rr = mk(r, r), c = rr * over(U2 - rr);
        g = t * c - rr * rr; gt = c;
        if (G.part != 1) { V h = num((L)(G.part * 1000), 1000); g = g * h; gt = gt * h; }
        return true;
    }
    if (G.what == FIXED) {
        Five X; for (int i = 0; i < 4; i++) X.v[i] = G.fix[i]; X.v[4] = t;
        V d[5];
        if (!total(X, false, U1, g, d)) return false;
        gt = d[4]; return true;
    }
    V w = U1 - t, P2 = PHI + U1, u = t + PHI * w, D = P2 * (P2 * t + w * w), iD = over(D), it = over(t);
    V R = u * u * iD, uP = U1 - PHI, Dt = P2 * (P2 - U2 * w);
    V Rt = (U2 * u * uP - R * Dt) * iD;
    g = (R - w) * it; gt = (Rt + U1 - g) * it;
    return true;
}

// ---------- f = sum of the five terms with the middle ear e eliminated ----------
static V ear(const V *v) { V o = U1; return ((o - v[2]) * (o - v[3]) - v[0] * (o - v[3]) - v[1] * (o - v[2])) * over(o - v[0] - v[1]); }
// clip: the enclosure may use facts that hold only in the region; e is then given
static bool total(const Five &X, bool clip, V e, V &f, V *d) {
    const V *v = X.v; V den = U1 - v[0] - v[1];
    if (den.a <= 0) return false;
    V i = over(den);
    if (!clip) e = ear(v);
    V ed[4] = {(e - (U1 - v[3])) * i, (e - (U1 - v[2])) * i, -((U1 - v[3] - v[1]) * i), -((U1 - v[2] - v[0]) * i)};
    V a[5] = {v[0], e, v[1], v[2], v[3]}, g[5]; V z = mk(0, 0);
    for (int j = 0; j < 5; j++) g[j] = z;
    f = z; V ft = z;
    for (int j = 0; j < 5; j++) {
        Term T; V c = v[4] * v[4] * (U1 - a[(j + 3) % 5]);
        if (!term(a[j], a[(j + 1) % 5], a[(j + 3) % 5], v[4], clip ? &c : 0, T)) return false;
        f = f + T.v; ft = ft + T.t;
        g[j] = g[j] + T.x; g[(j + 1) % 5] = g[(j + 1) % 5] + T.y; g[(j + 3) % 5] = g[(j + 3) % 5] + T.z;
    }
    int at[4] = {0, 2, 3, 4};
    for (int k = 0; k < 4; k++) d[k] = g[at[k]] + g[1] * ed[k];
    d[4] = ft;
    return true;
}

// ---------- the regular pentagon ----------
// F = f - lambda c - mu c^2, c = sum a - sum a a' - 1, in five free ears. On c = 0 it is f. lambda makes the regular pentagon critical.
static const int MU = 4;
static V BB[5][5][5][5];                                                         // products of the entries of a fixed matrix B, about orthogonal
static long parts;
static bool second_derivatives(const V *a, V t, V M[5][5], V D3[5][5][6], bool third) {
    V w = U1 - t, tw = t * w, tt = t * t, z0 = mk(0, 0);
    for (int i = 0; i < 5; i++) for (int j = 0; j < 5; j++) { M[i][j] = z0; if (third) for (int k = 0; k < 6; k++) D3[i][j][k] = z0; }
    V n[3] = {w, -tw, -t}, nt[3] = {-U1, -(U1 - U2 * t), -U1};                   // N_x, N_y, N_z and their derivatives in t
    for (int j = 0; j < 5; j++) {
        int at[3] = {j, (j + 1) % 5, (j + 3) % 5};
        V x = a[at[0]], y = a[at[1]], z = a[at[2]], N = t * (U1 - z) + w * x - tw * y;
        if (N.a <= 0) return false;
        V i = over(N), q1 = tt * i * i, q2 = U2 * q1 * i, q3 = num(3) * q2 * i;  // t^2/N^2, 2 t^2/N^3, 6 t^2/N^4
        V P = x * y, p[3] = {y, x, z0}, u = tt * i - U1, Nt = U1 - z - x - (U1 - U2 * t) * y;
        V ut = U2 * t * i - q1 * Nt, q1t = U2 * t * i * i - q2 * Nt, q2t = num(4) * t * i * i * i - q3 * Nt;
        for (int k = 0; k < 3; k++) for (int l = 0; l < 3; l++) {
            V pkl = (k != l && k < 2 && l < 2) ? U1 : z0;                        // second derivative of x y
            V h = pkl * u - (p[k] * n[l] + p[l] * n[k]) * q1 + P * n[k] * n[l] * q2;
            M[at[k]][at[l]] = M[at[k]][at[l]] + h;
            if (!third) continue;
            for (int m = 0; m < 3; m++) {
                V pkm = (k != m && k < 2 && m < 2) ? U1 : z0, plm = (l != m && l < 2 && m < 2) ? U1 : z0;
                V h3 = -((pkl * n[m] + pkm * n[l] + plm * n[k]) * q1) + (p[k] * n[l] * n[m] + p[l] * n[k] * n[m] + p[m] * n[k] * n[l]) * q2 - P * n[k] * n[l] * n[m] * q3;
                D3[at[k]][at[l]][at[m]] = D3[at[k]][at[l]][at[m]] + h3;
            }
            V ht = pkl * ut - (p[k] * nt[l] + p[l] * nt[k]) * q1 - (p[k] * n[l] + p[l] * n[k]) * q1t + P * (nt[k] * n[l] + n[k] * nt[l]) * q2 + P * n[k] * n[l] * q2t;
            D3[at[k]][at[l]][5] = D3[at[k]][at[l]][5] + ht;
        }
    }
    return true;
}
static bool concave(const V *off, V t, V small, int depth) {                    // off: offsets of the five ears from the regular one
    parts++; lost = false;
    V s5 = sqrt5(), star = (num(5) - s5) * num(1, 10), a[5], ac[5], tc = mk((t.a + t.b) / 2, (t.a + t.b) / 2);
    V c = mk(0, 0); static V M[5][5], C[5][5], D3[5][5][6], X3[5][5][6];
    for (int i = 0; i < 5; i++) { a[i] = star + off[i]; L m = (a[i].a + a[i].b) / 2; ac[i] = mk(m, m); }
    // c = (sum of the offsets)/sqrt 5 - sum of products of neighbouring offsets; on the segments needed |c| <= small
    V s = mk(0, 0), q = mk(0, 0);
    for (int i = 0; i < 5; i++) { s = s + off[i]; q = q + off[i] * off[(i + 1) % 5]; }
    c = s * over(s5) - q;
    if (c.a > small.b || c.b < -small.b) return true;
    c = mk(ma(c.a, -small.b), mi(c.b, small.b));
    bool ok = second_derivatives(a, t, M, D3, true) && second_derivatives(ac, tc, C, X3, false);
    if (ok) {
        // lambda = sqrt 5 (T_x + T_y + T_z) at the regular pentagon
        Term R; ok = term(star, star, star, t, 0, R); V lam = s5 * (R.x + R.y + R.z), E[5][5];
        for (int i = 0; ok && i < 5; i++) for (int j = 0; j < 5; j++) {
            V h = C[i][j];
            for (int k = 0; k < 5; k++) h = h + D3[i][j][k] * (a[k] - ac[k]);
            h = h + D3[i][j][5] * (t - tc);
            h = mk(ma(h.a, M[i][j].a), mi(h.b, M[i][j].b));
            V ci = U1 - a[(i + 1) % 5] - a[(i + 4) % 5], cj = U1 - a[(j + 1) % 5] - a[(j + 4) % 5];
            V cij = (i + 1) % 5 == j || (j + 1) % 5 == i ? -U1 : mk(0, 0);
            E[i][j] = h - lam * cij - num(2 * MU) * (ci * cj + c * cij);
        }
        L dia[5], rest[5][5]; double u[5];                                      // Q = -B E B^T; w_i Q_ii > sum of w_j |Q_ij| with weights w
        for (int i = 0; ok && i < 5; i++) for (int j = 0; j < 5; j++) {
            V h = mk(0, 0);
            for (int k = 0; k < 5; k++) for (int l = 0; l < 5; l++) h = h - BB[i][j][k][l] * E[k][l];
            if (bad(h)) ok = false;
            rest[i][j] = mag(h); if (i == j) dia[i] = h.a;
        }
        for (int i = 0; ok && i < 5; i++) { if (dia[i] <= 0) ok = false; else u[i] = 1 / sqrt((double)dia[i] / (double)ONE); }
        for (int i = 0; ok && i < 5; i++) {
            W left = (W)dia[i] * (L)(u[i] * 65536), right = 0;
            for (int j = 0; j < 5; j++) if (j != i) right += (W)rest[i][j] * ((L)(u[j] * 65536) + 1);
            if (left <= right) ok = false;
        }
    }
    if (ok && !lost) return true;
    if (!depth) return false;
    int w = 0; for (int i = 1; i < 5; i++) if (off[i].b - off[i].a > off[w].b - off[w].a) w = i;
    L wt = (t.b - t.a) / 2; V o1[5], o2[5], t1 = t, t2 = t;
    for (int i = 0; i < 5; i++) o1[i] = o2[i] = off[i];
    if (wt > off[w].b - off[w].a) t1.b = t2.a = (t.a + t.b) / 2;
    else o1[w].b = o2[w].a = (off[w].a + off[w].b) / 2;
    return concave(o1, t1, small, depth - 1) && concave(o2, t2, small, depth - 1);
}

// ---------- branch and bound ----------
enum { PROVED, REFUTED, GAVE_UP };
static const char *names[] = {"proved", "REFUTED", "GAVE UP"};
static long boxes, most = 100000000;
static double rho_of(double t) { double lo = 0, hi = .5; for (int i = 0; i < 60; i++) { double m = (lo + hi) / 2; (m * (2 - m) * (2 - m) < t ? lo : hi) = m; } return lo; }
static int prove(Goal G, V t, L cube) {
    V star = (num(5) - sqrt5()) * num(1, 10); lost = false;
    if (G.what == REGULAR && cube) {
        V off[5]; for (int i = 0; i < 5; i++) off[i] = mk(-cube, cube);
        off[1] = mk(-6 * cube, 6 * cube);                                        // e differs from the regular ear by at most 6 cube: checked below
        V sm = num(1, 4) * (num(3) * mk(cube, cube) * mk(cube, cube) + num(12) * mk(cube, cube) * mk(cube, cube));
        Five X; for (int i = 0; i < 4; i++) X.v[i] = star + mk(-cube, cube);
        V den = U1 - X.v[0] - X.v[1]; if (den.a <= 0) return GAVE_UP;
        V i = over(den), e = ear(X.v), sum = mk(0, 0);
        V ed[4] = {(e - (U1 - X.v[3])) * i, (e - (U1 - X.v[2])) * i, -((U1 - X.v[3] - X.v[1]) * i), -((U1 - X.v[2] - X.v[0]) * i)};
        for (int k = 0; k < 4; k++) sum = sum + mk(0, mag(ed[k]));
        if (lost || (num(6) - sum).a < 0) return GAVE_UP;
        if (!concave(off, t, sm, 60)) return GAVE_UP;
    }
    std::vector<Five> todo; Five B; size_t head = 0; long start = boxes;
    for (int i = 0; i < 4; i++) B.v[i] = mk(0, ONE);
    B.v[4] = t; todo.push_back(B);
    while (head < todo.size()) {
        if (G.search) B = todo[head++]; else { B = todo.back(); todo.pop_back(); }
        if (++boxes - start > most) return GAVE_UP;
        V *v = B.v;
        if (G.what != FIXED && G.part == 1 && v[0].b == 0 && v[1].b == 0) continue;
        if (G.what == FIXED && v[1].b == 0) continue;
        if (G.what == REGULAR && cube) { bool in = true; for (int i = 0; i < 4; i++) if (v[i].a < star.b - cube || v[i].b > star.a + cube) in = false; if (in) continue; }
        if (v[0].a + v[1].a > ONE || v[0].a + v[2].a > ONE || v[1].a + v[3].a > ONE) continue;
        // e in the region: largest ear; e + p <= 1, e + q <= 1; and the formula where the denominator is positive
        L big = ma(ma(v[0].a, v[1].a), ma(v[2].a, v[3].a)); V e = mk(big, mi(ONE - v[2].a, ONE - v[3].a));
        V low[4], up[4]; for (int i = 0; i < 4; i++) { low[i] = mk(v[i].a, v[i].a); up[i] = mk(v[i].b, v[i].b); }
        // e (1 - alpha - beta) = numerator >= 0, and the numerator is largest at the lower corner
        if (((U1 - low[2]) * (U1 - low[3]) - low[0] * (U1 - low[3]) - low[1] * (U1 - low[2])).b < 0) continue;
        lost = false;
        if (v[0].a + v[1].a < ONE) { V x = ear(low); if (!lost) e.b = mi(e.b, x.b); }
        lost = false;
        if (v[0].b + v[1].b < ONE && v[1].b + v[3].b <= ONE && v[0].b + v[2].b <= ONE) { V x = ear(up); if (!lost) e.a = ma(e.a, x.a); }
        if (e.a > e.b) continue;
        if (G.what == PAPER) G.rho = rho_of((double)(v[4].a + v[4].b) / 2 / (double)ONE);
        lost = false;
        V g, gt, f, d[5]; if (!goal(G, v[4], g, gt) || lost) return GAVE_UP;
        // crude bound term by term
        V a[5] = {v[0], e, v[1], v[2], v[3]}; W ub = -(W)g.a;
        for (int j = 0; j < 5; j++) {
            Term T; V x = a[j], y = a[(j + 1) % 5], z = a[(j + 3) % 5], c = v[4] * v[4] * (U1 - z); L best = mi(x.b, y.b);
            lost = false;
            if (term(x, y, z, v[4], &c, T) && !lost) best = mi(best, T.v.b);
            ub += best;
        }
        if (ub < 0) continue;
        double wt[5]; bool have = false, cut = false;
        lost = false;
        if (total(B, true, e, f, d) && !lost) {
            for (int i = G.what == FIXED; i < 2 && !cut; i++) if (v[i].b > 0 && d[i].b < 0) { cut = true; if (v[i].a == 0) { v[i].b = 0; todo.push_back(B); } }
            if (cut) continue;
            Five C; V fc, dc[5], gc, gct, none = mk(0, 0); for (int i = 0; i < 5; i++) { L m = (v[i].a + v[i].b) / 2; C.v[i] = mk(m, m); }
            if (total(B, false, none, f, d) && total(C, false, none, fc, dc) && goal(G, C.v[4], gc, gct)) {
                have = true; d[4] = d[4] - gt; W bound = (W)fc.b - gc.a;
                for (int i = 0; i < 5; i++) {
                    if (bad(d[i])) have = false;
                    L rad = ma(v[i].b - C.v[i].a, C.v[i].a - v[i].a); V p = mk(mag(d[i]), mag(d[i])) * mk(rad, rad);
                    wt[i] = (double)p.b; bound += p.b;
                }
                if (lost) have = false;
                if (have && bound < 0) continue;
                V ec = ear(C.v);
                if (have && fc.a > gc.b && ec.a >= 0 && C.v[0].a + C.v[2].a <= ONE && C.v[1].a + C.v[3].a <= ONE) return REFUTED;
            }
        }
        if (!have) for (int i = 0; i < 5; i++) wt[i] = (double)(v[i].b - v[i].a) * (i < 4 ? 1 : 0.05);
        int w = 0; for (int i = 1; i < 5; i++) if (wt[i] >= wt[w]) w = i;
        if (v[w].b - v[w].a < 64) return GAVE_UP;
        Five D = B; L m = v[w].a + (v[w].b - v[w].a) / 2; B.v[w].b = m; D.v[w].a = m; todo.push_back(D); todo.push_back(B);
    }
    return PROVED;
}
static void guess(double t, double *z) {                                         // floating point, only a guess
    double st = .01, best = -1;
    while (st > 1e-9) {
        bool up = false;
        for (int i = 0; i < 27; i++) {
            double y[3] = {z[0] + st * (i % 3 - 1), z[1] + st * (i / 3 % 3 - 1), z[2] + st * (i / 9 - 1)}, e = ((1 - y[1]) * (1 - y[2]) - y[0] * (1 - y[2])) / (1 - y[0]);
            double a[5] = {y[0], e, 0, y[1], y[2]}, f = 0;
            for (int j = 0; j < 5; j++) f += a[j] * a[(j + 1) % 5] * (t * t / (t * (1 - a[(j + 3) % 5]) + (1 - t) * a[j] - t * (1 - t) * a[(j + 1) % 5]) - 1);
            if (f > best) { best = f; memcpy(z, y, sizeof y); up = true; }
        }
        if (!up) st /= 2;
    }
}
static V root(L t) {                                                             // encloses the r with r (2 - r)^2 = t
    L r = (L)(rho_of((double)t / (double)ONE) * (double)ONE), lo = r, hi = r; V R;
    do { lo -= 16; R = mk(lo, lo); } while ((R * (U2 - R) * (U2 - R)).b > t);
    do { hi += 16; R = mk(hi, hi); } while ((R * (U2 - R) * (U2 - R)).a < t);
    return mk(lo, hi);
}
static bool member(const V *x) {                                                 // is the fixed pentagon a point of the region?
    V e = ear(x); L a = x[0].b, b = x[1].b, p = x[2].b, q = x[3].b;
    return x[0].a >= 0 && x[1].a >= 0 && x[2].a >= 0 && x[3].a >= 0 && e.a >= ma(ma(a, b), ma(p, q)) && a + b < ONE && a + p <= ONE && b + q <= ONE;
}
static bool better(Goal G, int what, V t) {                                      // the fixed pentagon against another goal, on the whole piece
    lost = false;
    if (!member(G.fix) || lost) return false;
    L m = (t.a + t.b) / 2, h = ma(t.b - m, m - t.a); V x, xt, y, yt, z, zt, c = mk(m, m), rad = mk(-h, h);
    if (!goal(G, t, z, xt) || !goal(G, c, x, zt)) return false;
    if (what == PAPER) {                                                         // m = r^2 (1 - r), and its derivative in t is r/(2 - r)
        V r = root(m), R = mk(root(t.a).a, root(t.b).b);
        y = r * r * (U1 - r); yt = R * over(U2 - R);
    } else { Goal A = G; A.what = what; if (!goal(A, t, z, yt) || !goal(A, c, y, zt)) return false; }
    return (x - y + (xt - yt) * rad).a > 0 && !lost;
}

static const long edge[8] = {835584, 19121466, 19121528, 19393382, 19393439, 20300000, 22145000, 25633307};   // r, units of 2^-26, as in maximum.cpp
static V tof(long n) { V r = mk((L)n << (S - 26), (L)n << (S - 26)); return r * (U2 - r) * (U2 - r); }
static bool range(const char *name, int what, int from, int pieces, L cube, L first) {
    L a = tof(edge[from]).a, b = tof(edge[from + 1]).b, w = first ? first : (b - a) / pieces + 1, big = (b - a) / pieces + 1; if (b > ONE) b = ONE;
    double c0 = clock(); long n = 0, b0 = boxes; double z[3] = {.09, .27, .28}; parts = 0;
    printf("%s: t from %.9f to %.9f\n", name, (double)a / (double)ONE, (double)b / (double)ONE); fflush(stdout);
    for (L x = a; x < b; n++) {
        V t = mk(x, mi(b, x + w)); Goal G; G.what = what; G.part = 1; G.search = false; G.rho = 0;
        if (what == FIXED) {
            guess((double)(t.a + t.b) / 2 / (double)ONE, z);
            G.fix[0] = mk((L)(z[0] * (double)ONE), (L)(z[0] * (double)ONE)); G.fix[1] = mk(0, 0); G.fix[2] = mk((L)(z[1] * (double)ONE), (L)(z[1] * (double)ONE)); G.fix[3] = mk((L)(z[2] * (double)ONE), (L)(z[2] * (double)ONE));
            if (!better(G, PAPER, t) || !better(G, REGULAR, t)) { if (w < 1024) { printf("  the fixed pentagon is not better near t = %.9f\n", (double)x / (double)ONE); return false; } w /= 2; n--; continue; }
        }
        int s = prove(G, t, cube);
        if (s != PROVED) { printf("  %s near t = %.9f\n", names[s], (double)x / (double)ONE); return false; }
        x = t.b; w = mi(2 * w, big);
    }
    printf("  proved, %ld pieces, %ld boxes", n, boxes - b0); if (parts) printf(", %ld boxes for the second derivatives", parts); printf("\n");
    fprintf(stderr, "  %s: %.0f seconds\n", name, (clock() - c0) / CLOCKS_PER_SEC);
    return true;
}
static bool planted(const char *text, int what, double k, double part) {
    Goal G; G.what = what; G.part = part; G.search = true; G.rho = 0; double t = k / (k + 1); L x = (L)(t * (double)ONE);
    int s = prove(G, mk(x, x + ONE / 1000000), 0); printf("  false claim: %s -> %s\n", text, names[s]); return s == REFUTED;
}
int main(int argc, char **argv) {
    U1 = num(1); U2 = num(2); PHI = (U1 + sqrt5()) * num(1, 2);
    double B[5][5];
    for (int i = 0; i < 5; i++) { double u = 2 * M_PI * i / 5; B[0][i] = sqrt(.2); B[1][i] = sqrt(.4) * cos(u); B[2][i] = sqrt(.4) * sin(u); B[3][i] = sqrt(.4) * cos(2 * u); B[4][i] = sqrt(.4) * sin(2 * u); }
    for (int i = 0; i < 5; i++) for (int j = 0; j < 5; j++) for (int k = 0; k < 5; k++) for (int l = 0; l < 5; l++) {
        L x = (L)(B[i][k] * 1048576), y = (L)(B[j][l] * 1048576); BB[i][j][k][l] = mk(x * y, x * y);      // exact, in units of 2^-40
    }
    const char *p = argc > 1 ? argv[1] : "all"; bool all = !strcmp(p, "all"), ok = true;
    if (all || !strcmp(p, "A")) ok &= range("A, paper", PAPER, 0, 200, 0, 0);
    if (all || !strcmp(p, "B")) ok &= range("B, third shape", FIXED, 2, 80, 0, 0);
    if (all || !strcmp(p, "C1")) ok &= range("C1, regular", REGULAR, 4, 50, ONE / 300, ONE / 10000);
    if (all || !strcmp(p, "C2")) ok &= range("C2, regular", REGULAR, 5, 80, ONE / 200, 0);
    if (all || !strcmp(p, "C3")) ok &= range("C3, regular", REGULAR, 6, 150, ONE / 150, 0);
    if (all || !strcmp(p, "errors")) {
        printf("planted errors\n");
        ok &= planted("M(k) is the maximum for k near 5.19", PAPER, 5.19, 1);
        ok &= planted("M(k) is the maximum for k near 7", PAPER, 7, 1);
        ok &= planted("for k near 1 the bound can be a little smaller than M(k)", PAPER, 1, .99);
        ok &= planted("the regular pentagon is the best for k near 5.4", REGULAR, 5.4, 1);
        ok &= planted("the regular pentagon is the best for k near 2", REGULAR, 2, 1);
    }
    printf(ok ? "ALL PROVED\n" : "FAILED\n");
    return !ok;
}
