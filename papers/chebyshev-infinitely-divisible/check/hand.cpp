// The numbers in Lemma 3(b) and in Appendix A (lam >= 400), recomputed with interval arithmetic.
// Each line compares a computed interval with the number that the paper uses. eps = 1/20 is the worst case, see the text of the paper.
#include "iv.h"
static bool all = true; static const double EPS = .05;
static void line(const char *what, I v, char rel, double used) {
  bool ok = rel == '<' ? v.b <= used : v.a >= used; all = all && ok;
  printf("%-4s %-66s [%.7g, %.7g] %s %.7g\n", ok ? "ok" : "BAD", what, v.a, v.b, rel == '<' ? "<=" : ">=", used);
}
static I a_of(double lam) {   // a = A - 1, A = 2 lam (I0/I1 - 1)
  I L(lam), q = sq(L) / I(4), N(0), D(0), t(1);
  for (int k = 0; k < 60 + (int)(2 * lam); k++) { N = N + t; D = D + t / I(k + 1); t = t * q / I((k + 1.) * (k + 1.)); }
  N.b *= 1 + 1e-14; D.b *= 1 + 1e-14; return I(2) * (I(2) * N / D - L) - I(1);
}
static I pw(I x, int k) { I r(1); while (k--) r = r * x; return r; }
static I Pow(I x, double p) { return I(wdn(std::pow(x.a, p)) * (1 - 1e-15), wup(std::pow(x.b, p)) * (1 + 1e-15)); }   // x > 0, p > 0
static const I S2P = Sqrt(TPI);
static I normal(I u) { return Exp(-(sq(u) / I(2))) / S2P; }
// upper bound of E[F(|z|) om; |eps y z| <= pi] for eps y <= .051. om <= exp(delta z^4/24), delta = .0026, for |z| <= 12;
// beyond 12: om e^(-z^2/2) <= e^(-2 z^2/pi^2) and F(z) <= C z^6
template <class F> static I moment(F fun, double C, double from = 0, bool oneSide = false) {
  const int N = 24000; I s(0), d(.0026);
  for (int i = (int)(from * N / 12); i < N; i++) { I z(12. * i / N, 12. * (i + 1) / N), h = I(12) / I(N); s = s + h * fun(z) * Exp(d * pw(z, 4) / I(24) - sq(z) / I(2)); }
  I c = I(2) / sq(PI), tail = I(C) * pw(I(12), 5) * Exp(-(c * I(144))) / (I(2) * c) * I(1.1);
  s = (s + I(0, tail.b)) / S2P; return oneSide ? s : I(2) * s;
}
int main() {
  const I e(1 / 20. * (1 - 1e-16), 1 / 20. * (1 + 1e-16)), one(1), w = e / TPI;
  puts("Lemma 3(b), lam = 3");
  I c = sq(PI) / I(6) - one, a3 = a_of(3), M3 = sq(PI) * Sqrt(PI / I(6)) / (I(3) * Sqrt(Sqrt(I(3))));
  line("M(3)", M3, '<', 1.81); line("2 pi^2/6 - 1 - a(3)", I(2) * c + one - a3, '>', 1.88);
  I r3 = I(6.72) * Sqrt(I(3)), c3 = sq(PI) / r3, M6 = sq(PI) / I(3) * Sqrt(PI / r3);
  line("4 e^-2 M e^(-c'/2)/c'^2 at b = 6.72 sqrt 3", I(4) * M6 * Exp(-(c3 / I(2)) - I(2)) / sq(c3), '<', .85);
  puts("A.1 facts");
  line("1600 a(40) - 30", I(1600) * a_of(40) - I(30), '<', 1);
  line("400 a(400)", I(400) * a_of(400), '<', .7525); line("400 a(400)", I(400) * a_of(400), '>', .75);
  line("4 pi^2/6", I(4) * sq(PI) / I(6), '<', 6.5798); line("4 pi^2/6", I(4) * sq(PI) / I(6), '>', 6.5797);
  line("(2 pi)^4/120", pw(TPI, 4) / I(120), '<', 12.99);
  { // sign of f at v = .32 x^2 and .36 x^2, x = eps^(1/3) in (0,.3685]; f/eps^2 without terms below e^-100
    double lo = 9, hi = -9;
    for (int i = 0; i < 4000; i++) {
      I x(.3685 * i / 4000, .3685 * (i + 1) / 4000), A(1, 1.0019), u = I(.32), v = I(.36);
      I f1 = I(6.5798) * A.b * pw(u, 3) - I(.75) * u * sq(x) - Exp(-(I(6) * sq(u) * x)) / I(4) + I(1e-9);
      I f2 = I(6.5797) * pw(v, 3) - I(.7525) * v * sq(x) - I(12.99) * A.b * pw(v, 5) * pw(x, 4) - Exp(-(I(6) * sq(v) * x)) / I(4) - I(1e-9);
      hi = max(hi, f1.b); lo = min(lo, f2.a);
    }
    line("eps^(1/3)", Pow(e, 1. / 3), '<', .3685);
    line("f/eps^2 at v = .32 eps^(2/3), largest value", I(hi), '<', -.009); line("f/eps^2 at v = .36 eps^(2/3), least value", I(lo), '>', .05);
  }
  line("sin(pi/10)/(1/10)", Sin(PI / I(10)) * I(10), '>', 3.09);
  { I X = I(19) * sq(I(.32)) * Pow(I(20), 2. / 3), R = I(13.2) * ((X + one) * Exp(-X) / I(722) + (I(32) + one) * Exp(-I(32)) / I(128));   // lam R
    line("19 lam v0^2", X, '>', 14.3); line("lam R/P", R * S2P / e, '<', 1e-5); line("lam R/(P eps)", R * S2P / sq(e), '<', 2e-4); }
  line("log(E om) X, X = lam/y^2 >= 40: .125 + .15625/40, then exp", (Exp((I(.125) + I(.15625) / I(40)) / I(40)) - one) * I(40), '<', .13);
  puts("A.1 moments, eps y <= .051");
  line("E om", moment([](I) { return I(1); }, 1e-6), '<', 1.002);
  line("E z^2 om", moment([](I z) { return sq(z); }, 1e-4), '<', 1.01);
  line("E z^4 om", moment([](I z) { return pw(z, 4); }, 1e-2), '<', 3.017);
  line("E z^6 om", moment([](I z) { return pw(z, 6); }, 1), '<', 15.2);
  line("E (z^2/2-1)+ om", moment([](I z) { I u = sq(z) / I(2) - I(1); return I(max(0., u.a), max(0., u.b)); }, 1e-4), '<', .14);
  line("E (1-q)^2 om", moment([](I z) { I d = sq(z) / I(2), q(max(0., (d - I(.0026) * pw(z, 4) / I(24)).a), d.b); return sq(I(1) - q); }, 1e-2), '<', .78);
  line("E (2+z^4) om", moment([](I z) { return pw(z, 4) + I(2); }, 2e-2), '<', 5.02);
  line("E om; z > 1.8849", moment([](I) { return I(1); }, 1e-6, 1.8849, true), '<', .0305);
  { // E X^2 (1+w|X|)^2 om/(h^2+1), X = h-z, |h| <= 1.92, by Cauchy-Schwarz for |X|^3; E X^2 om, E X^4 om from the even moments
    double hi = 0; for (int i = 0; i < 192; i++) { I h2 = sq(I(i / 100., (i + 1) / 100.)), e2 = h2 * I(1.002) + I(1.01), e4 = sq(h2) * I(1.002) + I(6) * h2 * I(1.01) + I(3.017);
      hi = max(hi, ((e2 + I(2) * w * Sqrt(e2 * e4) + sq(w) * e4) / (h2 + one)).b); }
    line("E X^2(1+w|X|)^2 om/(h^2+1), largest value", I(hi), '<', 1.1); }
  puts("A.2 window |y-1| <= .3 eps");
  line("range of h, left end", -(I(.6) * PI / (one - I(.3) * e)), '>', -1.92); line("range of h, right end", I(.6) * PI, '<', 1.89);
  line("coefficient of the first term, 2 sqrt(2 pi) .7525", I(2) * S2P * I(.7525), '<', 3.7725);
  line("exponent .5(1-(.6 pi eps)^2/12)", (one - sq(I(.6) * PI * e) / I(12)) / I(2), '>', .4996);
  line("3 (b eps) w^2/eps^2 1.1", I(3.3) * I(6) / sq(TPI), '<', .5016);
  line("y^2 J'': E f z^4/12 - 1.03 eps^2 E z^6 om/60 - (2 pi)^4 1e-5/12", (I(3) - I(6.58) * pw(w, 3) * I(48) * Sqrt(I(2) / PI)) / I(12) - I(1.04) * sq(e) * I(15.2) * I(1.0022) / I(60) - pw(TPI, 4) * I(1e-5) / I(12), '>', .238);
  line("coefficient of eps^(4/3) in p'(s0+)", I(2) * sq(PI) * I(1.0019) * sq(I(.36)) + (I(1.08) - I(.75) * I(.3685)) * I(.3685), '<', 2.9);
  I h0 = TPI * I(.32) * Pow(I(20), 1. / 3); line("h0", h0, '>', 5.45);
  line("exponent of the s0 term .5(1-x^2/12)", (one - sq(e * I(1.015) * (h0 + I(1.92))) / I(12)) / I(2), '>', .49);
  line("8 .7525", I(8) * I(.7525), '<', 6.021); line("4 A 1.01", I(4) * I(1.0019) * I(1.01), '<', 4.13);
  line("(12/pi) sqrt(1.1 .78)", I(12) / PI * Sqrt(I(1.1) * I(.78)), '<', 3.6); line(".51 5.02 + .001/eps in the last terms", I(.51) * I(5.02), '<', 2.6);
  line("2 lam max l / eps", I(4) / I(3) * I(.7525) * Sqrt(I(.7525) / I(19.62)), '<', .1965);
  { double hi = -99; for (int i = 0; i < 3810; i++) {
      I h(-1.92 + i / 1000., -1.92 + (i + 1) / 1000.), h2 = sq(h), u = h0 - h;
      I s = I(3.7725) * Exp(-(I(.4996) * h2)) - I(6) * (one - I(2) * w * h - normal(u) / u - I(.5016) * e * (h2 + one))
          + I(5.0133) * I(2.9) * Pow(I(20), 2. / 3) * Exp(-(I(.49) * sq(u))) + e * (I(6.021) * I(.14) + I(4.13) * (h2 + one) + I(3.6) * Sqrt(h2 + one) + I(2.6)) + I(.001);
      hi = max(hi, s.b); }
    line("S(h) on [-1.92,1.89], largest value", I(hi), '<', -1.29);
    I t(3.7);   // the estimate by hand
    line("chord of 3.7725 e^(-.4996 t) on [0,3.7]", I(3.7725) * (one - Exp(-(I(.4996) * t))) / t, '>', .85);
    line("term 3: 6 (Phi(1.89-h0) + .5016/20)", I(6) * (normal(h0 - I(1.89)) / (h0 - I(1.89)) + I(.5016) * e), '<', .152);
    line("term 3: slopes in t", I(6) * I(.5016) * e, '<', .151); line("term 3: slope in |h|", I(12) * w, '<', .096);
    line("term 4 at h = 1.89", I(5.0133) * I(2.9) * Pow(I(20), 2. / 3) * Exp(-(I(.49) * sq(h0 - I(1.89)))), '<', .21);
    line("terms 5 to 7 at t = 0", e * (I(6.021) * I(.14) + I(4.13) + I(3.6) + I(2.6)) + I(.001), '<', .56); line("terms 5 to 7, slopes", e * (I(4.13) + I(1.8)), '<', .297);
    line("sum at t = 0, plus .096^2/(4 .4)", I(3.7725) - I(6) + I(.152) + I(.21) + I(.56) + sq(I(.096)) / I(1.6), '<', -1.29); }
  { // window, s >= 1.5/y, |v| >= V: |1-q|G <= 1, |2-10q+4q^2|G <= 8, s <= 3.1|v|; integrals of v^k kappa beyond V
    I V = I(1.5) / I(1.015) - one, b = I(6) / e, B = Exp(-(b * sq(V))) / (I(2) * b) * I(1.1);
    line("window, everything beyond s = 1.5/y, per eps", S2P / (I(2) * sq(e)) * (I(9.61) * (I(4) * sq(b) * pw(V, 3) + I(2) * b * V) + I(24.8) * b * V + I(8) / V) * B, '<', 1e-6); }
  puts("A.3 outside the window (values at eps = 1/20)");
  line("b w^2/(2 eps)", I(3) / sq(TPI), '<', .076);
  line("second part of Q_1: .75/pi phi(0) - 13.19/(2 pi)^3 2 phi(0), per eps", I(1.5) / TPI * (normal(I(0)) - I(1e-6)) - I(13.19) / pw(TPI, 3) * I(2) * normal(I(0)), '>', .0528);
  line("Q_1: b w^2/(2 eps) - .0528 + tiny", I(3) / sq(TPI) - I(.0528) + I(2e-6), '<', .0233);
  line("b eps/(1+2 b w^2)", I(6) / (one + I(12) * e / sq(TPI)), '>', 5.91);
  line("1.0022 3.017/24 + 1e-5 (2 pi)^4/24", (I(1.0022) * I(3.017) + I(1e-5) * pw(TPI, 4)) / I(24), '<', .1267);
  line("(3 - 6.58 w^3 E|z|^7)/24, E|z|^7 = 48 sqrt(2/pi)", (I(3) - I(1e-9) - I(6.58) * pw(w, 3) * I(48) * Sqrt(I(2) / PI)) / I(24), '>', .12499);
  line("1.0022 15.2/720", I(1.0022) * I(15.2) / I(720), '<', .0212);
  line("(2 lam/P) int l /eps = 2 sqrt(2 pi) .7525^2/(4 6.54)", I(2) * S2P * sq(I(.7525)) / I(26.16), '<', .1086);
  I h1 = (one - Exp(-I(.5)));
  line("(a) gain minus loss in d/eps^0: .3(5.91 (1-e^-.5)) - .2534", I(.3) * I(5.91) * h1 - I(.2534), '>', .44);
  line("(a) .3 .44 - .0328", I(.3) * I(.44) - I(.0328), '>', .09); line("(a) .065 eps + .1965 .0305", I(.065) * e + I(.1965) * I(.0305), '<', .0095);
  line("(a) (1-e^-.5)/2 - .1267 - .0328 eps", h1 / I(2) - I(.1267) - I(.0328) * e, '>', .06);
  I u1 = I(5.91) * sq(I(.3) / (one + I(.3) * e)) * e;
  line("(a) everything beyond s = 1.5/y, per eps", S2P / (I(2) * sq(e)) * Exp(-(I(1.5) / e)) / (I(6) / e), '<', 1e-6);
  line("Phi(-h0) per eps", normal(h0) / h0 / e, '<', 1e-6);
  line("(b) y = 1+.3 eps, E/eps", I(.1244) * I(.6) + (one - Exp(-u1)) / (I(2) * e) - I(.0233) - I(.0004) - I(.0047) - I(.1086) - I(.01), '>', .18);
  line("(b) peaks j >= 2, y <= 1.2, per eps", S2P / (I(2) * sq(e)) * Exp(-I(7.5)) / I(60), '<', .01);
  line("(c) sum of the Gaussian bumps, y <= 3", one + I(2.01) * Exp(-(I(120) / I(9))), '<', 1.00001);
  line("(c) y = 1.2", I(.1244) * I(.44) + (one - I(1.00001) * I(1.003)) / I(2) - I(.1323) * e, '>', .04);
  line("(c) coefficient of J1 for y <= 8", I(.12499) - I(.0212) * sq(e) * I(65), '>', .1215);
  line("(c) coefficient of J1 for y <= 2.05/eps", I(.12499) - I(.0212) * (sq(I(2.05)) + sq(e)), '>', .0358);
  line("(c) sqrt(pi/6)", Sqrt(PI / I(6)), '<', .7237);
  auto Ny = [&](double y) { return PI / I(4) * (one + I(.7237) * Sqrt(e) * I(y)); };
  line("(c) y = 3", I(.1215) * I(8) + one / I(2) - Ny(3) - I(.1323) * e, '>', .29); line("(c) y = 8", I(.0358) * I(63) + one / I(2) - Ny(8) - I(.1323) * e, '>', .9);
  line("(c) slope at y = 3: .243 3 - (pi/4) .7237 sqrt eps", I(.243) * I(3) - PI / I(4) * I(.7237) * Sqrt(e), '>', .6);
  line("(c) slope at y = 8: .0716 8 - (pi/4) .7237 sqrt eps", I(.0716) * I(8) - PI / I(4) * I(.7237) * Sqrt(e), '>', .4);
  line("(d) eps^2 J1", (one - sq(e) * I(3.017) / I(12)) / I(2) - I(6.58) * pw(w, 3) * I(4) * Sqrt(I(2) / PI) * I(1.0001) - I(2) / sq(I(2.05)) * I(1.0022) * I(1.002) - I(1e-6), '>', .0212);
  line("(d) eps^(1/2) Q_y, main part", S2P / I(2) * Sqrt(PI / I(6)), '<', .907);
  line("(d) .0212/eps^2 - .907/eps^(1/2) - .1323 eps", I(.0212) / sq(e) - I(.907) / Sqrt(e) - I(.1323) * e, '>', 4);
  puts(all ? "ALL CONSTANTS CONFIRMED" : "A CONSTANT IS WRONG"); return all ? 0 : 1;
}
