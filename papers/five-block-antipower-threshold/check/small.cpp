// Small exponents (Proposition "small" of the paper). Usage: small first last pmin pmax
// Finds all words of length 6k+4 that contain a given seed and avoid k-powers and five-antipowers.
//   P = 0: the seed is the first letter 0, and only extensions to the right are made (plain search, used for k = 10)
//   P = 1, 2, 3: the seed is Z repeated k-1 times, where Z = 0, or 01, or 001 and its two rotations
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
using namespace std;
using U = uint64_t;
const int C = 210;
U w[2 * C], revw[2 * C];
int k, N, H, P;
long long visits, hits;
void need(bool ok, const char *what) { // cannot be switched off
  if (!ok) {
    fprintf(stderr, "FAILED: %s\n", what);
    exit(1);
  }
}
U mask(int b) { return (U(1) << b) - 1; } // 0 < b < 64
// The low bits of a[i] are the letters that start i steps from the new end, reading inwards.
bool legal(int n, U *a) {
  for (int p = 1; p * k <= n; p++) {
    int l = p * (k - 1);
    while (l > 0) {
      int i = max(0, l - 63);
      if ((a[i] ^ a[i + p]) & mask(l - i))
        break;
      l = i;
    }
    if (!l)
      return false;
  }
  for (int b = 3; 5 * b <= n; b++) { // there are fewer than five different blocks of length 1 or 2
    U m = mask(b), v = a[0] & m, x = a[b] & m, y = a[2 * b] & m;
    if (v == x || v == y || x == y)
      continue;
    U z = a[3 * b] & m;
    if (v == z || x == z || y == z)
      continue;
    U t = a[4 * b] & m;
    if (v == t || x == t || y == t || z == t)
      continue;
    return false;
  }
  return true;
}
// Every word that is found must have the six defects of the theorem.
void check(int l, int r) {
  ++hits;
  string s;
  for (int i = l; i < r; i++)
    s += char(48 + ((i < C ? revw[i] : w[2 * C - i]) & 1));
  need(k % 10 == 5 && P == 2, "a word where there should be none");
  bool family = false;
  for (int a = 1; a <= 4; a++) {
    bool ok = true;
    for (int i = a; i <= a + 6 * k - 1; i++) {
      int t = (i - a) % (2 * k);
      if ((s[i - 1] == s[i]) != (t == 0 || t == 2 * k - 1))
        ok = false;
    }
    family |= ok;
  }
  need(family, "shape of a longest word");
}
void extend(int r, int l, bool left) {
  visits++;
  if (r - l == N) {
    check(l, r);
    return;
  }
  if (!left && P && 2 * (r - C - H) >= N - H) { // right flank at least as long as the left one
    revw[r] = 0;
    for (int i = r - 1; i >= C; i--)
      revw[i] = revw[i + 1] * 2 + (w[2 * C - i] & 1);
    extend(r, l, true);
  }
  for (int j = 0; j < 2; j++) {
    if (left) {
      revw[l - 1] = revw[l] * 2 + j;
      if (legal(r - l + 1, revw + l - 1))
        extend(r, l - 1, true);
    } else {
      w[2 * C - r] = w[2 * C - r + 1] * 2 + j;
      if (legal(r - l + 1, w + 2 * C - r))
        extend(r + 1, l, false);
    }
  }
}
int main(int argc, char **argv) {
  need(argc == 5, "four arguments");
  for (k = atoi(argv[1]); k <= atoi(argv[2]); k++)
    for (P = atoi(argv[3]); P <= atoi(argv[4]); P++) {
      H = P ? P * (k - 1) : 1;
      N = 6 * k + 4;
      need(N < C && N / 5 < 63, "range of k");
      visits = hits = 0;
      for (int phase = 0; phase < (P == 3 ? 3 : 1); phase++) {
        for (int i = 0; i < H; i++)
          w[C - i] = 2 * w[C - i + 1] + (P == 3 ? (i % 3 == phase) : P ? i % P : 0);
        extend(C + H, C, false);
      }
      printf("k=%d p=%d length=%d visits=%lld words=%lld\n", k, P, N, visits, hits);
      fflush(stdout);
    }
}
