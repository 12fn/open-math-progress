// Lemma 7 of the paper, the part 0 <= u <= 5.7, 8 <= v <= 14:  (mu(u)/mu(v) - 1)^2 < (0.79/v) d(u,v),
// where d(u,v) = pi (g(v) - g(u))/k(v) + u - v = int_u^v (k(p)/k(v) - 1) dp. Also a_0(8) + 0.869 < 1.
// End-point rule on [u1,u2] x [v1,v2]: d decreases in u and increases in v, so it is taken at (u2,v1);
// mu(u)/mu(v) decreases in u and increases in v, so it is taken at (u1,v2); 0.79/v at v2.
#include "iv.h"
int main() {
    R least = 9;
    long n = 0;
    for (int i = 0; i < 600; i++) for (int j = 0; j < 57; j++) {
        R v1 = 8 + i / 100.L, v2 = i == 599 ? 14 : 8 + (i + 1) / 100.L, u1 = j / 10.L, u2 = j == 56 ? 5.7L : (j + 1) / 10.L;
        Pt A = pt(I(v1)), B = pt(I(v2)), U1 = pt(I(u1)), U2 = pt(I(u2));
        I d = PI * (A.g - U2.g) / A.k + I(u2) - I(v1), r = U1.mu / B.mu - I(1), t = I(0.79L) / I(v2) * d - r * r;
        n++; least = std::min(least, t.a);
        if (!(t.a > 0)) { printf("FAIL pair at u = %.4Lg, v = %.4Lg\n", u1, v1); return 1; }
    }
    Pt z = pt(I(8));
    R s = (z.E * z.a / z.mu).b + 0.869001L;
    if (!(s < 1)) { printf("FAIL a_0(8)\n"); return 1; }
    printf("PROVED for u <= 5.7, 8 <= v <= 14, %ld cells, least difference %.4Lf; a_0(8) + 0.869 < %.5Lf\n", n, least, s);
}
