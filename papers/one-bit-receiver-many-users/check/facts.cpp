// Lemma 5 of the paper, the part 0 <= p <= 24, by bisection of [0,24]:
//   (i) q^2 - q' > 0 (k is convex)   (ii) q - 2 nu/mu > 0   (iii) q > 0.45   (iv) the inequality of Lemma 4 for v = 8.
// End-point rule: on [p1,p2] the functions E, mu, nu, M_2, M_3, k decrease and X, a, a', a'' increase.
#include "iv.h"
static R least[4] = {9, 9, 9, 9};
static long cells = 0;
static I k8;
static I second(I X, I a1) {         // a''(X) at a point
    if (X.b < 0.05L) {
        I s(0), pw(1);
        for (int j = 2; j < 30; j++) { s = s + pw * I(j * (j - 1)) / I(2 * j + 1); pw = pw * X; }
        s.b = up(s.b + pw.b * 400);
        return s;
    }
    I o = I(1) - X;
    return (I(1) / (o * o) - I(3) * a1) / (I(2) * X);
}
static bool ok(const Pt& A, const Pt& B) {
    I mu(B.mu.a, A.mu.b), nu(B.nu.a, A.nu.b), m2(B.m2.a, A.m2.b), m3(B.m3.a, A.m3.b), E(B.E.a, A.E.b), k(B.k.a, A.k.b);
    I a(A.a.a, B.a.b), a1(A.a1.a, B.a1.b), a2(second(A.X, A.a1).a, second(B.X, B.a1).b), tw = I(2) / PI;
    I L = nu / mu, X1 = tw * mu * E, X2 = -(tw * E * (nu + mu / I(2)));                    // X' and X''
    I q = I(0.5L) + L - a1 / a * X1;                                                       // q = -k'/k
    I dq = -(m2 / (I(4) * mu)) + L * L - (a2 / a - (a1 / a) * (a1 / a)) * X1 * X1 - a1 / a * X2;
    I c = q * q - dq, e = q - I(2) * L;                                                    // c = k''/k
    I lam = m2 / (I(4) * nu), tau = I(3) * lam * lam - m3 / (I(8) * nu);
    I t = (k8 - k) * tau + I(3) * q * k * lam - k * c;
    if (!(c.a > 0 && e.a > 0 && q.a > 0.45L && t.a > 0)) return false;
    least[0] = std::min(least[0], c.a); least[1] = std::min(least[1], e.a);
    least[2] = std::min(least[2], q.a); least[3] = std::min(least[3], t.a);
    return true;
}
static void go(R p1, R p2, const Pt& A, const Pt& B, int d) {
    cells++;
    if (ok(A, B)) return;
    if (d > 18) { printf("FAIL facts at p = %.6Lg\n", p1); exit(1); }
    R m = (p1 + p2) / 2;
    Pt C = pt(I(m), true);
    go(p1, m, A, C, d + 1); go(m, p2, C, B, d + 1);
}
int main() {
    k8 = I(pt(I(8)).k.a);
    for (int i = 0; i < 96; i++) go(i / 4.L, (i + 1) / 4.L, pt(I(i / 4.L), true), pt(I((i + 1) / 4.L), true), 0);
    printf("PROVED on [0,24], %ld cells; least lower bounds: (i) %.4Lf, (ii) %.5Lf, (iii) %.6Lf, (iv) %.4Lg; k(8) >= %.6Lf\n",
           cells, least[0], least[1], least[2], least[3], k8.a);
}
