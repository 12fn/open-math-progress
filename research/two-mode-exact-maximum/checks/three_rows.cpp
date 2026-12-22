// Finite part of extension-three-rows.md, with certified bounds.
//
//   g++ -O2 -std=c++17 -pthread three_rows.cpp -o three_rows && ./three_rows [threads] [list file]
//
// A connected bipartite graph with rows 0 (root), 1, 2 and n columns enters only through the integer
// matrix J = M M^T: diagonal d0,d1,d2, off-diagonal w01,w02,w12. Write J' for J without row 0.
// For z above the top eigenvalue of J' the vector t(z) = (z-J')^{-1} (w01,w02)^T is positive and
// decreases with z, and det(z-J) has the sign of z-mu, where mu is the top eigenvalue of J.
// So if z >= mu then t(z) <= t(mu) and sqrt(z) >= lambda, and
//      F(z) = ( N - sum_i (1+d_i/sqrt z) t_i(z) ) / sqrt(1 + t_1(z)^2 + t_2(z)^2 )
// is an upper bound for the score D (if its numerator is positive, else D <= 0).
// For z <= mu, F(z) is a lower bound, if its numerator is positive.
// The test points z are K/2^s with integers K. The sign tests are exact, in 128-bit integers.
// F is evaluated in intervals: every rounded operation is widened by one unit in the last place.
// No eigenvalue routine is used, and the floating-point Newton steps only suggest where to put z.
#include <atomic>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <thread>
#include <vector>
using std::vector;
typedef __int128 I;

static inline double up(double x) { return std::nextafter(x, INFINITY); }
static inline double dn(double x) { return std::nextafter(x, -INFINITY); }
struct Iv { double l, h; };
static inline Iv pt(double x) { return {x, x}; }                       // exact values only
static inline Iv operator+(Iv a, Iv b) { return {dn(a.l + b.l), up(a.h + b.h)}; }
static inline Iv operator-(Iv a, Iv b) { return {dn(a.l - b.h), up(a.h - b.l)}; }
static inline Iv mulp(Iv a, Iv b) { return {dn(a.l * b.l), up(a.h * b.h)}; }   // both >= 0
static inline Iv divp(Iv a, Iv b) { return {dn(a.l / b.h), up(a.h / b.l)}; }   // a >= 0, b > 0
static inline Iv root(Iv a) { return {dn(std::sqrt(a.l)), up(std::sqrt(a.h))}; }
static void die(const char *s) { fprintf(stderr, "FAILED: %s\n", s); exit(1); }

struct G { int d0, d1, d2, a, b, c; };                                 // a=w01, b=w02, c=w12

// sign information at z = K/2^s:  0 if z is not above the spectrum of J',
// otherwise +1, 0+2, -1 for det(z-J) > 0, = 0, < 0
static int side(const G &g, int64_t K, int s) {
    I u = I(1) << s, x = K - g.d0 * u, y = K - g.d1 * u, v = K - g.d2 * u;
    I a = g.a * u, b = g.b * u, c = g.c * u;
    if (y <= 0 || v <= 0 || y * v - c * c <= 0) return 0;
    I det = x * (y * v - c * c) - a * (a * v + b * c) - b * (b * y + a * c);
    return det > 0 ? 1 : det < 0 ? -1 : 2;
}
static Iv F(const G &g, int N, int64_t K, int s, bool &pos) {
    double z = std::ldexp(double(K), -s);                              // exact, K < 2^53
    Iv y = pt(z - g.d1), v = pt(z - g.d2);                             // exact as well
    Iv den = mulp(y, v) - pt(double(g.c) * g.c);
    if (!(den.l > 0)) die("denominator");
    Iv t1 = divp(mulp(pt(g.a), v) + pt(double(g.b) * g.c), den);
    Iv t2 = divp(mulp(pt(g.b), y) + pt(double(g.a) * g.c), den);
    if (t1.l < 0) t1.l = 0;
    if (t2.l < 0) t2.l = 0;
    Iv lam = root(pt(z)), one = pt(1);
    Iv sum = one + divp(pt(g.d0), lam) + mulp(one + divp(pt(g.d1), lam), t1)
                 + mulp(one + divp(pt(g.d2), lam), t2);
    Iv num = pt(N) - sum, nrm = root(one + mulp(t1, t1) + mulp(t2, t2));
    pos = num.l > 0;
    if (!pos) return {-1e9, num.h > 0 ? up(num.h) : 0};                // norm >= 1
    return divp(num, nrm);
}
static double guess(const G &g) {                                      // Newton from above, no guarantee needed
    double z = std::fmax(g.d0 + g.a + g.b, std::fmax(g.d1 + g.a + g.c, g.d2 + g.b + g.c));
    for (int i = 0; i < 60; i++) {
        double x = z - g.d0, y = z - g.d1, v = z - g.d2;
        double p = x * y * v - 2.0 * g.a * g.b * g.c - x * g.c * g.c - y * g.b * g.b - v * g.a * g.a;
        double q = x * y + y * v + x * v - double(g.a) * g.a - double(g.b) * g.b - double(g.c) * g.c;
        double e = p / q;
        if (!(e > 1e-13 * z)) break;
        z -= e;
        if (e < 1e-9 * z) break;
    }
    return z;
}
static double upper(const G &g, int N, int s) {
    int64_t K = int64_t(std::ceil(std::ldexp(guess(g), s))) + 1, step = 1;
    for (int r; (r = side(g, K, s)) != 1 && r != 2; step *= 2) { K += step; if (step > (int64_t(1) << 40)) die("no upper point"); }
    bool pos;
    return F(g, N, K, s, pos).h;
}
static double lower(const G &g, int N, int s) {
    int64_t K = int64_t(std::floor(std::ldexp(guess(g), s))) - 1, step = 1;
    for (int r; (r = side(g, K, s)) != -1 && r != 2; step *= 2) { if (r == 0) return -1e9; K -= step; if (step > (int64_t(1) << 40)) die("no lower point"); }
    bool pos;
    Iv f = F(g, N, K, s, pos);
    return pos ? f.l : -1e9;
}
static G graph(int d0, int d1, int d2, int b01, int b02, int b12, int b3) {
    return {d0, d1, d2, b01 + b3, b02 + b3, b12 + b3};
}
// enclosures of R = sqrt(n/3), (R+6/5)^2 and sqrt(tau) (Step 1 of the proof)
static Iv kappa() { return divp(pt(6), pt(5)); }
static Iv Rad(int n) { return root(divp(pt(n), pt(3))); }
static Iv capmu(int n) { Iv x = Rad(n) + kappa(); return mulp(x, x); }
static Iv sqtau(int n) {
    Iv Dm = pt(n + 2) - Rad(n) - kappa(), q = divp(kappa(), Dm);
    return root(q + q + mulp(q, q));
}

struct Best { double lo, margin; G g; long count; };
// best endpoint path; margin is a certified lower bound for best minus second best
static Best paths(int n) {
    int M = n >= 27 ? int(std::floor(capmu(n).h)) : n;
    Best r{-1e9, 0, {}, 0};
    vector<double> hi; vector<G> all;
    for (int d0 = 1; d0 <= M; d0++) for (int d1 = 2; d1 <= M; d1++) {
        int d2 = n + 2 - d0 - d1;
        if (d2 < 1 || d2 > M) continue;
        G g = graph(d0, d1, d2, 1, 0, 1, 0);
        double lo = lower(g, n + 3, 32);
        if (lo > r.lo) { r.lo = lo; r.g = g; }
        hi.push_back(upper(g, n + 3, 32)); all.push_back(g);
    }
    double second = -1e9;
    for (size_t i = 0; i < all.size(); i++)
        if (all[i].d0 != r.g.d0 || all[i].d1 != r.g.d1) second = std::fmax(second, hi[i]);
    r.margin = dn(r.lo - second); r.count = long(all.size());
    return r;
}
static double others_all(int n, long &cnt) {                           // every other connected graph
    double best = -1e9;
    for (int b01 = 0; b01 <= n; b01++) for (int b02 = 0; b01 + b02 <= n; b02++)
    for (int b12 = 0; b01 + b02 + b12 <= n; b12++) for (int b3 = 0; b01 + b02 + b12 + b3 <= n; b3++) {
        if (!b3 && (b01 > 0) + (b02 > 0) + (b12 > 0) < 2) continue;    // disconnected
        if (!b3 && b12 == 1 && b01 + b02 == 1) continue;               // endpoint path, or its mirror image
        int r = n - b01 - b02 - b12 - b3;
        for (int p0 = 0; p0 <= r; p0++) for (int p1 = 0; p0 + p1 <= r; p1++) {
            G g = graph(p0 + b01 + b02 + b3, p1 + b01 + b12 + b3, r - p0 - p1 + b02 + b12 + b3, b01, b02, b12, b3);
            best = std::fmax(best, upper(g, n + 3, 24)); cnt++;
        }
    }
    return best;
}
static double others_two(int n, long &cnt) {                           // w01+w02 >= 2 and loss <= R+6/5 possible
    double cap = capmu(n).h, lim = up(up(3 * cap) - n), st = sqtau(n).h, best = -1e9;
    int M = int(std::floor(cap)), top = int(std::floor(lim));
    for (int b3 = 0; b3 <= top; b3++) for (int b01 = 0; b01 <= top; b01++) for (int b02 = 0; b02 <= top; b02++) {
        int w = b01 + b02 + 2 * b3;
        if (w < 2) continue;
        double need = dn(w / st);
        for (int b12 = 0; b01 + b02 + b12 + b3 <= n; b12++) {
            int E = b01 + b02 + b12 + 2 * b3;
            if (dn(E + need) > lim) break;
            if (!b3 && !b12 && (!b01 || !b02)) continue;               // disconnected
            for (int d0 = b01 + b02 + b3; d0 <= M; d0++) for (int d1 = b01 + b12 + b3; d1 <= M; d1++) {
                int d2 = n + E - d0 - d1;
                if (d2 > M) continue;
                if (d2 < b02 + b12 + b3) break;
                best = std::fmax(best, upper(graph(d0, d1, d2, b01, b02, b12, b3), n + 3, 20)); cnt++;
            }
        }
    }
    return best;
}

int main(int argc, char **argv) {
    int threads = argc > 1 ? atoi(argv[1]) : 4;
    const int A = 7, B = 1200;
    vector<Best> P(B + 1);
    vector<double> other(B + 1, 0);
    vector<long> cnt(B + 1, 0);
    std::atomic<int> next(0);
    vector<std::thread> pool;
    for (int i = 0; i < threads; i++) pool.emplace_back([&] {
        for (int j; (j = next++) <= B - A;) {
            int n = j < 293 ? 299 - j : j + A;                          // the expensive sizes first
            P[n] = paths(n);
            if (n <= 26) other[n] = others_all(n, cnt[n]);
            else if (n <= 299) other[n] = others_two(n, cnt[n]);
        }
    });
    for (auto &t : pool) t.join();

    double w0 = 1e9, w1 = 1e9, w2 = 1e9, w3 = 1e9; int a0 = 0, a1 = 0, a2 = 0, a3 = 0;
    long c1 = 0, c2 = 0, c3 = 0;
    for (int n = A; n <= B; n++) {
        if (n >= 27) {                                                  // slack in loss <= R + 6/5
            double s = ((pt(P[n].lo) + Rad(n) + kappa()) - pt(n + 2)).l;
            if (s < w0) { w0 = s; a0 = n; }
        }
        if (n <= 299) {
            double s = dn(P[n].lo - other[n]);
            if (n <= 26) { c1 += cnt[n]; if (s < w1) { w1 = s; a1 = n; } }
            else { c2 += cnt[n]; if (s < w2) { w2 = s; a2 = n; } }
        }
        c3 += P[n].count;
        if (P[n].margin < w3) { w3 = P[n].margin; a3 = n; }
    }
    if (!(w0 > 0 && w1 > 0 && w2 > 0 && w3 > 0)) die("a margin is not positive");
    printf("sizes 27..1200: best path has loss <= R+6/5, slack at least %.6f (n=%d)\n", w0 - 1e-6, a0);
    printf("sizes 7..26: %ld other connected graphs, all below the best path by at least %.6f (n=%d)\n", c1, w1 - 1e-6, a1);
    printf("sizes 27..299: %ld graphs with w01+w02>=2, all below the best path by at least %.6f (n=%d)\n", c2, w2 - 1e-6, a2);
    printf("sizes 7..1200: %ld paths, one winner at each size, margin at least %.3e (n=%d)\n", c3, w3 * (1 - 1e-3), a3);
    if (argc > 2) {
        FILE *f = fopen(argv[2], "w");
        if (!f) die("cannot write list");
        fprintf(f, "# n d0 d1 d2: the unique best network with 3 vertices on the root side\n");
        for (int n = A; n <= B; n++) fprintf(f, "%d %d %d %d\n", n, P[n].g.d0, P[n].g.d1, P[n].g.d2);
        fclose(f);
    }
    return 0;
}
