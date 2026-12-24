// The computer-assisted part of Theorem 3 (iii) of the paper.
//
// Gamma law of shape s = alpha + 1, K = (x^2 - 2(s+1)x + s(s+1)) / sqrt(2s(s+1)), t = g sqrt(2s(s+1)).
// Then exp(-tK) = exp(g P(x)), P(x) = 2(s+1)x - x^2 - s(s+1), and t^2/2 = g^2 s(s+1).
//   A  (l E|K|)/2 <= 0.4812 for 0.067 <= s <= 0.2
//   B  E exp(-tK) <= exp(t^2/2) for 0.067 <= s <= 0.2 and 0.34 <= g(s+1), g <= 1/s
//   C  for each s in [0.06, 0.066] there is a t with E exp(-tK) > exp(t^2/2)
// The remaining t in case B are done by hand in the paper.
//
// Rounding: every operation is done in double precision and then moved outwards by 8 units of 2^-52 (relative).
// The result is a proof if exp, log, pow and tgamma of the C library are right up to 8 such units and the compiler
// keeps the order of the operations (no -ffast-math).
//
// usage: gamma_cert          runs A, B, C
//        gamma_cert planted  three false claims, which must be refused
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstring>
#include <vector>
using std::vector;
const double EPS = 8 * 2.220446049250313e-16;
double U(double x) { return x + std::fabs(x) * EPS; }   // upwards
double D(double x) { return x - std::fabs(x) * EPS; }   // downwards
double powU(double a, double b) { return U(std::pow(a, b)); }
double powD(double a, double b) { return D(std::pow(a, b)); }
double diffU(double a, double b) { return U(U(a) - D(b)); }
double diffD(double a, double b) { return D(D(a) - U(b)); }

// upper bound of l E|K| = u (r^s e^-r + q^s e^-q) / Gamma(1+s), u^2 = s+1, r = u^2+u, q = u^2-u, on [s1, s2], s2 <= 0.4
double J_upper(double s1, double s2) {
    double u1 = D(std::sqrt(D(1 + s1))), u2 = U(std::sqrt(U(1 + s2)));
    double r1 = D(u1 * D(u1 + 1)), r2 = U(u2 * U(u2 + 1)), q1 = D(u1 * D(u1 - 1)), q2 = U(u2 * U(u2 - 1));
    if (!(r1 > 1 && q2 < 1 && s2 <= 0.4)) return 1e9;
    double a = U(powU(r2, s2) * U(std::exp(-r1))), b = U(powU(q2, s1) * U(std::exp(-q1)));   // q < 1: the smaller exponent
    return U(U(u2 * U(a + b)) / D(std::tgamma(U(1 + s2))));                                  // Gamma decreases on (1, 1.46)
}

vector<double> X;   // cells for x: finer near 0, end at 12
void cells(double h) {
    X.clear();
    for (double x = 1e-6; x < 0.02; x *= 1.05) X.push_back(x);
    for (double x = 0.02; x < 1; x += h) X.push_back(x);
    for (double x = 1; x < 3; x += h) X.push_back(x);
    for (double x = 3; x < 12; x += 4 * h) X.push_back(x);
    X.push_back(12);
}

// s x^(s-1) integrated over [a, b], a and b both <= 1 or both >= 1: bounds for all s in [s1, s2]
double weightU(double a, double b, double s1, double s2) {
    return b <= 1 ? U(U(s2 / s1) * diffU(std::pow(b, s1), std::pow(a, s1))) : diffU(std::pow(b, s2), std::pow(a, s2));
}
double weightD(double a, double b, double s1, double s2) {
    return std::max(0., b <= 1 ? D(D(s1 / s2) * diffD(std::pow(b, s2), std::pow(a, s2))) : diffD(std::pow(b, s1), std::pow(a, s1)));
}

// upper bound of log E exp(-tK) - t^2/2 on the box s in [s1, s2], g in [g1, g2]
double excess_upper(double s1, double s2, double g1, double g2) {
    double top = U(s2 + 1);
    auto f = [&](double a, double b) {   // exp(gP(x) - x) on [a, b]
        double c = std::min(std::max(a, top), b);
        double P = U(U(c * U(2 * top - c)) - D(s1 * D(s1 + 1)));
        P = U(P + 1e-14);
        return U(std::exp(U(U((P > 0 ? g2 : g1) * P) - a)));
    };
    double S = U(powU(X[0], s1) * f(0, X[0]));
    for (size_t i = 0; i + 1 < X.size(); i++) S = U(S + U(weightU(X[i], X[i + 1], s1, s2) * f(X[i], X[i + 1])));
    S = U(S + U(std::exp(-12.)));        // x > 12: P < 0 and s x^(s-1) <= 1
    double L = std::log(U(S / D(std::tgamma(U(1 + s2)))));
    return U(U(L) - D(D(g1 * g1) * D(s1 * D(s1 + 1)))) + 1e-14;
}

// lower bound of log E exp(-tK) - t^2/2 for all s in [s1, s2] and one g
double excess_lower(double s1, double s2, double g) {
    double S = 0;
    for (size_t i = 0; i + 1 < X.size(); i++) {
        double a = X[i], b = X[i + 1], q = U(s2 * U(s2 + 1)), v = D(s1 + 1);
        double Pa = D(a * D(2 * v - a)), Pb = D(b * D(2 * v - b));   // P is concave: its least value is at an end
        double P = D(std::min(Pa, Pb) - q) - 1e-14;
        S = D(S + D(weightD(a, b, s1, s2) * D(std::exp(D(D(g * P) - b) - 1e-14))));
    }
    double L = std::log(D(S / U(std::tgamma(D(1 + s1)))));
    return D(D(L) - U(U(g * g) * U(s2 * U(s2 + 1)))) - 1e-14;
}

long boxes; double largest;
bool divide(double s1, double s2, double g1, double g2, int depth) {
    boxes++;
    double v = excess_upper(s1, s2, g1, g2);
    if (v < 0) { largest = std::max(largest, v); return true; }
    if (depth > 26) return false;
    if ((s2 - s1) * 2 * (g2 + 1 / s1) > g2 - g1) {
        double m = (s1 + s2) / 2;
        return divide(s1, m, g1, g2, depth + 1) && divide(m, s2, g1, g2, depth + 1);
    }
    double m = (g1 + g2) / 2;
    return divide(s1, s2, g1, m, depth + 1) && divide(s1, s2, m, g2, depth + 1);
}
bool strip(double s1, double s2, double h) {
    cells(h); boxes = 0; largest = -1e9;
    double g1 = 0.34 / (1 + s2) - 1e-9, g2 = 1 / s1 + 1e-9;
    for (int j = 0; j < 30; j++) if (!divide(s1, s2, g1 + (g2 - g1) * j / 30, j == 29 ? g2 : g1 + (g2 - g1) * (j + 1) / 30, 0)) return false;
    return true;
}
bool partA(double lo, double hi, double claim, double &m) {
    m = 0; int n = 14000;
    for (int i = 0; i < n; i++) m = std::max(m, J_upper(lo + (hi - lo) * i / n - 1e-12, lo + (hi - lo) * (i + 1) / n + 1e-12));
    return m / 2 < claim;
}
double partC(double lo, double hi, int n) {
    cells(0.0004); double least = 1e9;
    for (int i = 0; i < n; i++) {
        double a = lo + (hi - lo) * i / n - 1e-12, b = lo + (hi - lo) * (i + 1) / n + 1e-12, m = -1e9;
        for (double t = 2.4; t < 2.8; t += 0.1) m = std::max(m, excess_lower(a, b, t / std::sqrt(2 * a * (a + 1))));
        least = std::min(least, m);
    }
    return least;
}

int main(int argc, char **argv) {
    double m;
    if (argc > 1 && !std::strcmp(argv[1], "planted")) {
        bool a = !partA(0.06, 0.2, 0.4812, m), b = !strip(0.066, 0.067, 0.0007), c = !(partC(0.0665, 0.0675, 100) > 0);
        printf("planted: (l E|K|)/2 <= 0.4812 for s >= 0.06    %s\n", a ? "refused" : "ACCEPTED");
        printf("planted: the bound holds for s in [0.066, 0.067]  %s\n", b ? "refused" : "ACCEPTED");
        printf("planted: the bound fails for s in [0.0665, 0.0675] %s\n", c ? "refused" : "ACCEPTED");
        return a && b && c ? 0 : 1;
    }
    bool ok = partA(0.067, 0.2, 0.4812, m);
    printf("A  (l E|K|)/2 <= %.4f for 0.067 <= s <= 0.2: %s\n", std::ceil(m / 2 * 1e4) / 1e4, ok ? "certified" : "FAILED");
    double e[] = {0.067, 0.0675, 0.068, 0.069, 0.07, 0.075, 0.08, 0.09, 0.1, 0.12, 0.15, 0.2 + 1e-9};
    double h[] = {.0007, .001, .0015, .002, .003, .004, .005, .005, .005, .005, .005};
    for (int i = 0; i < 11; i++) {
        bool r = strip(e[i], e[i + 1], h[i]); ok = ok && r;
        printf("B  the bound holds for s in [%g, %g]: %s, %ld boxes\n", e[i], e[i + 1], r ? "certified" : "FAILED", boxes);
        fflush(stdout);
    }
    double c = partC(0.06, 0.066, 600); ok = ok && c > 0;
    printf("C  the bound fails for every s in [0.06, 0.066]: %s, least excess %.4f\n", c > 0 ? "certified" : "FAILED", std::floor(c * 1e4) / 1e4);
    printf(ok ? "GAMMA CERTIFICATE COMPLETE\n" : "GAMMA CERTIFICATE FAILED\n");
    return ok ? 0 : 1;
}
