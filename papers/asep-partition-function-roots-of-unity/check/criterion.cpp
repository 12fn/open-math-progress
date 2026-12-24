// The criterion for all single weights, exhaustively over small prime fields: every q not 0, 1 and all a, b, c, d
// not 0, -1. The weights come from the tableaux (tab.h). Over F_p every q is a root of unity.
#include "tab.h"
int main(int argc, char** argv) {
  std::vector<int> primes = {5, 7, 11};
  if (argc > 1) primes.push_back(atoi(argv[1]));
  long all = 0;
  for (int p : primes) {
    P = p;
    const int rmax = 2, size = p < 11 ? 6 : 5;       // r <= rmax, n + r <= size
    std::vector<std::string> ws[3][7];
    for (int r = 0; r <= rmax; r++) for (int n = 1; n + r <= size; n++) { std::string w; words(n, r, w, ws[r][n]); }
    long cases = 0, zero = 0, bad = 0;
    for (u q = 2; q < P; q++) for (u a = 1; a < P - 1; a++) for (u b = 1; b < P - 1; b++)
      for (u c = 1; c < P - 1; c++) for (u d = 1; d < P - 1; d++) {
        u e = sub(1, q), al = mul(e, inv(mul(a + 1, c + 1))), be = mul(e, inv(mul(b + 1, d + 1)));
        u ga = sub(0, mul(al, mul(a, c))), de = sub(0, mul(be, mul(b, d)));
        Rates T(al, be, ga, de, q, size, rmax);
        for (int r = 0; r <= rmax; r++) for (int n = 1; n + r <= size; n++) {
          bool z = true, rule = false;
          for (auto& w : ws[r][n]) if (T.weight(w)) { z = false; break; }
          for (int i = r; i < r + n; i++) for (int j = r; i + j <= 2 * r + n - 1; j++) {
            u x = pw(q, i), y = pw(q, j);
            if (mul(x, mul(a, b)) == 1 && mul(y, mul(c, d)) == 1) rule = true;
            if (mul(x, mul(a, d)) == 1 && mul(y, mul(b, c)) == 1) rule = true;
          }
          cases++; zero += z; bad += z != rule;
        }
      }
    printf("F_%d: all q not 0, 1, all a, b, c, d not 0, -1, r <= %d, n + r <= %d: %ld cases, all weights 0 in %ld, mismatches %ld\n",
           p, rmax, size, cases, zero, bad);
    fflush(stdout); all += bad;
  }
  return all != 0;
}
