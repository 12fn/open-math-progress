// Finite part of the certificate for one N = 2m (Lemma 7 of the paper). Integers only: no floating point anywhere.
// All roundings are explicit floors (num.h), so every number called "lower bound" below is one.
//
// Usage: cert D Q tau small   (standard input: N I, then for i = 0..I the line  hlo hhi e  rlo rhi g )
//   hlo*2^e <= h_i <= hhi*2^e  encloses the coefficient of h,   rlo*2^g <= 1/i! <= rhi*2^g .
//   tau: V = 1 + h + h^2 - (tau/1024) p^2 exp(2x), cut at degree D (small = 0)
//        or V = 1/(1-h), cut at D with a weight that falls to 0 between 2N and D+1 (small = 1).
//   How V and q are chosen plays no part in the proof. The program prints them exactly, as it uses them.
// Output: D Q, V_0..V_D, q_0..q_Q, and the lower bounds of H_i, G_i for i = I-Q..I.
// Exit code 1 and one line "REFUSED ..." if some H_i or G_i (i <= I) or some G_i - 1/i! (N <= i <= I) is not shown to be >= 0.
#include "num.h"

int main(int argc, char **argv) {
  if (argc != 5) return 2;
  const int D = atoi(argv[1]), Q = atoi(argv[2]), tau = atoi(argv[3]), small = atoi(argv[4]);
  int N, I;
  if (scanf("%d %d", &N, &I) != 2 || N < 2 || N % 2 || D < 2 * N || Q < 1 || I < D || I < Q) return 2;
  std::vector<Num> hl(I + 1), hu(I + 1), rl(I + 1), ru(I + 1);
  for (int i = 0; i <= I; i++) {
    long long a, b, c, d; int e, g;
    if (scanf("%lld %lld %d %lld %lld %d", &a, &b, &e, &c, &d, &g) != 6) return 2;
    hl[i] = {a, e}; hu[i] = {b, e}; rl[i] = {c, g}; ru[i] = {d, g};
  }
  Sum s;
  // the choice of V
  std::vector<Num> V(D + 1, ZERO); V[0] = ONE;
  if (small) {
    std::vector<Num> C(D + 1, ZERO); C[0] = ONE;             // about 1/(1-h)
    for (int i = 1; i <= D; i++) {
      s.clear(); for (int k = N; k <= i; k++) s.add(hl[k], C[i - k]);
      C[i] = V[i] = s.low();
      if (i > 2 * N) { s.clear(); s.add(C[i], {(((int64_t)(D + 1 - i)) << 20) / (D + 1 - 2 * N), -20}); V[i] = s.low(); }
    }
  } else {
    for (int i = N; i <= D; i++) {
      s.clear(); s.add(hl[i]);
      if (i >= 2 * N) {
        for (int k = N; k <= i - N; k++) s.add(hl[k], hl[i - k]);
        Num t = floor61((Wide)rl[N].m * rl[N].m, 2 * rl[N].e);
        t = floor61((Wide)t.m * rl[i - 2 * N].m, t.e + rl[i - 2 * N].e + i - 2 * N);
        t = floor61((Wide)t.m * tau, t.e - 10);
        s.add(neg(t));
      }
      V[i] = s.low();
    }
  }
  // K = 1 - (1-h)V,  G = e^x V/(1-q),  H = (K-q)/(1-q)
  std::vector<Num> q(Q + 1, ZERO), H(I + 1, ZERO), G(I + 1, ZERO); G[0] = ONE;
  for (int i = 1; i <= I; i++) {
    s.clear();
    for (int l = 0; l <= D && l <= i - N; l++) s.add(V[l], V[l].m >= 0 ? hl[i - l] : hu[i - l]);
    if (i <= D) s.add(neg(V[i]));
    Num K = s.low();
    if (i <= Q && K.m > 0) q[i] = floor61((Wide)K.m * (small ? 716 : 512), K.e - 10);     // q >= 0, about 0.7 K or 0.5 K
    s.clear(); s.add(K); if (i <= Q) s.add(neg(q[i]));
    for (int k = 1; k <= Q && k < i; k++) s.add(q[k], H[i - k]);
    H[i] = s.low();
    s.clear();
    for (int l = 0; l <= D && l <= i; l++) s.add(V[l], V[l].m >= 0 ? rl[i - l] : ru[i - l]);
    for (int k = 1; k <= Q && k <= i; k++) s.add(q[k], G[i - k]);
    G[i] = s.low();
    s.clear(); s.add(G[i]); s.add(neg(ru[i]));
    const char *bad = H[i].m < 0 ? "H_i >= 0" : G[i].m < 0 ? "G_i >= 0" : i >= N && s.low().m < 0 ? "G_i >= 1/i!" : 0;
    if (bad) { printf("REFUSED %s not shown at i = %d\n", bad, i); return 1; }
  }
  printf("%d %d\n", D, Q);
  for (Num a : V) printf("%lld %d\n", (long long)a.m, a.e);
  for (Num a : q) printf("%lld %d\n", (long long)a.m, a.e);
  for (int i = I - Q; i <= I; i++) printf("%lld %d %lld %d\n", (long long)H[i].m, H[i].e, (long long)G[i].m, G[i].e);
}
