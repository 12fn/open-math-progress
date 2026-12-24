// Totals from the tableaux (tab.h) against formula (4), the theorem for equal rates and the theorem for four rates.
// Residues modulo a prime near 2^61 that is 1 mod L, q of exact order L. A value that is not 0 proves that the total
// is not identically 0 in characteristic 0. A value 0 at random parameters is strong evidence only; the proof is in the paper.
#include "tab.h"
static std::mt19937_64 G(20261222);
static u rnd() { return 2 + G() % (P - 3); }
static u poch(u x, u q, int n) { u r = 1; while (n-- > 0) { r = mul(r, sub(1, x)); x = mul(x, q); } return r; }
static u binom(int m, int k, u q) {                // Pascal's rule, so that roots of unity do no harm
  std::vector<u> g(k + 1, 0); g[0] = 1;
  for (int i = 1; i <= m; i++) for (int j = std::min(i, k); j >= 1; j--) g[j] = add(g[j - 1], mul(pw(q, j), g[j]));
  return g[k];
}
struct Par { u a, b, c, d; };
static void rates(const Par& p, u q, u* o) {
  u A = mul(add(1, p.a), add(1, p.c)), B = mul(add(1, p.b), add(1, p.d)), e = sub(1, q);
  if (!A || !B) { puts("bad point"); exit(1); }
  o[0] = mul(e, inv(A)); o[1] = mul(e, inv(B));
  o[2] = sub(0, mul(o[0], mul(p.a, p.c))); o[3] = sub(0, mul(o[1], mul(p.b, p.d)));
}
static u formula(const Par& p, u q, u xi, int n, int r) {      // right side of (4)
  u al[4]; rates(p, q, al);
  u ia = inv(p.a), iq = inv(q), ix = inv(xi), Q = pw(q, r), sum = 0;
  for (int s = 0; s <= n; s++) {
    std::vector<u> h(n - s + 1, 0); h[0] = 1;
    for (int i = 0; i <= r + s; i++) {
      u z = mul(p.a, pw(q, i)), y = add(add(1, xi), add(z, mul(xi, inv(z))));
      for (int m = 1; m <= n - s; m++) h[m] = add(h[m], mul(y, h[m - 1]));
    }
    u t = mul(pw(sub(0, mul(xi, ia)), s), pw(iq, r * s + s * (s - 1) / 2));
    t = mul(t, binom(r + s, r, q));
    t = mul(t, mul(poch(mul(mul(p.a, p.b), Q), q, s), mul(poch(mul(mul(mul(p.a, p.c), ix), Q), q, s), poch(mul(mul(p.a, p.d), Q), q, s))));
    t = mul(t, poch(mul(mul(mul(p.a, p.b), mul(p.c, p.d)), pw(q, 2 * r + s)), q, n - s));
    sum = add(sum, mul(t, h[n - s]));
  }
  return mul(sum, pw(mul(mul(al[0], al[1]), inv(sub(1, q))), n));
}
static int md(int a, int L) { return ((a % L) + L) % L; }
// ab = q^(-i), cd = q^(-j): total, single weights
static bool ruleA(int i, int j, int L, int n, int r) { int R = r % L, p = md(i - r, L), t = md(j - r, L); return n >= p + t + 1 - (p + t + R >= 2 * L - 1 ? L : 0); }
static bool weightsA(int i, int j, int L, int n, int r) { return n >= md(i - r, L) + md(j - r, L) + 1; }
// alpha beta = q^e gamma delta: total
static bool ruleB(int e, int L, int n, int r) { int R = r % L, N = (n + r) % L; return R >= 1 && md(1 + e - R, L) <= N && N <= R - 1; }
// equal rates: total, single weights (as in the theorem for equal rates)
static bool equalTotal(int L, int n, int r) {
  int R = r % L;
  if (L % 2) return R == 1 ? (n + r) % L == 0 : R >= 2 && L + 1 - R <= (n + r) % L && (n + r) % L <= R - 1;
  return n >= (R <= L / 2 ? L + 1 - 2 * R : 2 * L + 1 - 2 * R);
}
static bool equalWeights(int L, int n, int r) { int R = r % L; return L % 2 == 0 && n >= (R <= L / 2 ? L + 1 - 2 * R : 3 * L + 1 - 2 * R); }
struct Cnt { long tot = 0, van = 0, bad = 0, early = 0; };
int main(int argc, char** argv) {
  long fail = 0;
  const int LE = argc > 1 ? atoi(argv[1]) : 10, LF = argc > 2 ? atoi(argv[2]) : 6;
  { long c = 0, bad = 0;
    for (int L : {1, 1, 2, 3, 4, 5, 6, 7, 8, 10}) {
      P = bigprime(L); u q = L == 1 ? rnd() : root(L, G), xi = rnd(), al[4], a2[4];
      Par p{rnd(), rnd(), rnd(), rnd()}, p2{p.a, p.c, p.b, p.d}; rates(p, q, al); rates(p2, q, a2);
      auto Z = totals(Rates(al[0], al[1], al[2], al[3], q, 8, 9), xi, 17);
      for (int r = 0; r <= 9; r++) for (int n = 0; n <= 8; n++) { c++; bad += Z[r][n] != formula(p, q, xi, n, r); }
      Z = totals(Rates(al[0], al[1], al[2], al[3], q, 8, 9), 1, 17);       // symmetry in a, b, c, d for xi = 1
      auto Y = totals(Rates(a2[0], a2[1], a2[2], a2[3], q, 8, 9), 1, 17);
      u f = mul(al[0], al[1]), g = mul(a2[0], a2[1]);
      for (int r = 0; r <= 9; r++) for (int n = 0; n <= 8; n++) { c++; bad += mul(Z[r][n], pw(g, n)) != mul(Y[r][n], pw(f, n)); }
    }
    printf("formula (4) with random xi, and the symmetry for xi = 1: %ld values, r <= 9, n <= 8, q generic or of order 2..10, mismatches %ld\n", c, bad);
    fail += bad; }
  auto pr = [&](const char* s, Cnt& k) {
    printf("%s: %ld cases, total 0 in %ld", s, k.tot, k.van);
    if (k.early) printf(" (in %ld of them not all weights)", k.early);
    printf(", mismatches %ld\n", k.bad); fail += k.bad; };
  Cnt t;
  for (int L = 2; L <= LE; L++) {
    P = bigprime(L); u q = root(L, G), a = rnd(), al[4]; int X = 2 * L + 4, Gm = 2 * L;
    rates({a, a, sub(0, inv(a)), sub(0, inv(a))}, q, al);
    if (al[0] != al[1] || al[0] != al[2] || al[0] != al[3]) return 1;
    Rates T(al[0], al[0], al[0], al[0], q, X, Gm); auto Z = totals(T, 1, X + Gm), Zx = totals(T, rnd(), X + Gm);
    for (int r = 0; r <= Gm; r++) for (int n = 1; n <= X; n++) {
      bool z = !Z[r][n], g = equalTotal(L, n, r); t.tot++; t.van += z; t.bad += z != g || z != !Zx[r][n];
      t.early += z && !equalWeights(L, n, r); }
  }
  printf("orders 2..%d, r <= 2L, n <= 2L + 4, xi = 1 and random xi\n", LE); pr("  equal rates", t);
  Cnt A, A2, D, B, C, E;
  for (int L = 2; L <= LF; L++) {
    P = bigprime(L); int X = 2 * L + 2, Gm = 2 * L - 1;
    auto run = [&](Par p, u q, u xi, Cnt& k, auto g, auto w) {
      u al[4]; rates(p, q, al); auto Z = totals(Rates(al[0], al[1], al[2], al[3], q, X, Gm), xi, X + Gm);
      for (int r = 0; r <= Gm; r++) for (int n = 1; n <= X; n++) { bool z = !Z[r][n]; k.tot++; k.van += z; k.bad += z != g(n, r); k.early += z && !w(n, r); } };
    for (int i = 0; i < L; i++) for (int j = 0; j < L; j++) {
      u q = root(L, G), tau = pw(q, L - i), sg = pw(q, L - j), a = rnd(), b = rnd(), c = rnd(), e = rnd();
      auto g = [&](int n, int r) { return ruleA(i, j, L, n, r); }; auto w = [&](int n, int r) { return weightsA(i, j, L, n, r); };
      run({a, mul(tau, inv(a)), c, mul(sg, inv(c))}, q, i % 2 ? 1 : rnd(), A, g, w);
      run({e, b, mul(tau, inv(e)), mul(sg, inv(b))}, q, 1, A2, g, g);
      if (i == j) run({a, a, mul(tau, inv(a)), mul(tau, inv(a))}, q, 1, D, g, w);
    }
    for (int e = 0; e < L; e++) {
      u q = root(L, G), a = rnd(), b = rnd(), c = rnd();
      auto g = [&](int n, int r) { return ruleB(e, L, n, r); }; auto w = [](int, int) { return false; };
      run({a, b, c, mul(pw(q, L - e), inv(mul(a, mul(b, c))))}, q, e % 2 ? 1 : rnd(), B, g, w);
    }
    { u q = root(L, G), a = rnd(), tau = rnd(); auto g = [](int, int) { return false; };
      run({rnd(), rnd(), rnd(), rnd()}, q, 1, C, g, g); run({a, a, mul(tau, inv(a)), mul(tau, inv(a))}, q, 1, C, g, g); }
  }
  printf("orders 2..%d, r < 2L, n <= 2L + 2, all residues i, j, e\n", LF);
  pr("  ab = q^(-i), cd = q^(-j)", A); pr("  ac = q^(-i), bd = q^(-j), xi = 1", A2);
  pr("  alpha = beta, gamma = delta = -q^(-i) alpha", D); pr("  alpha beta = q^e gamma delta", B); pr("  other ratios", C);
  P = bigprime(1);
  for (int i = -2; i <= 10; i++) for (int j = -2; j <= 10; j++) {     // q of huge order
    u q = rnd(), iq = inv(q), a = rnd(), c = rnd(), al[4];
    u tau = i >= 0 ? pw(iq, i) : pw(q, -i), sg = j >= 0 ? pw(iq, j) : pw(q, -j);
    rates({a, mul(tau, inv(a)), c, mul(sg, inv(c))}, q, al);
    auto Z = totals(Rates(al[0], al[1], al[2], al[3], q, 7, 5), rnd(), 12);
    for (int r = 0; r <= 5; r++) for (int n = 1; n <= 7; n++) { bool z = !Z[r][n], w = i >= r && j >= r && i + j <= 2 * r + n - 1; E.tot++; E.van += z; E.bad += z != w; }
  }
  pr("random q (of huge order), ab = q^(-i), cd = q^(-j), -2 <= i, j <= 10, r <= 5, n <= 7", E);
  return fail != 0;
}
