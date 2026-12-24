// Numbers m * 2^e with integers, |m| <= 2^62, and lower bounds of sums of products. No floating point.
// Products are summed exactly in 128-bit integers after an explicit floor of each term. Overflow is excluded by the sizes
// given in the comments.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
typedef __int128 Wide;
typedef unsigned __int128 UWide;
struct Num { int64_t m; int e; };
static const Num ZERO = {0, 0}, ONE = {1, 0};

static int bits(Wide a) {
  UWide u = a < 0 ? -(UWide)a : (UWide)a;
  uint64_t hi = u >> 64, lo = u;
  return hi ? 128 - __builtin_clzll(hi) : lo ? 64 - __builtin_clzll(lo) : 0;
}
static Num floor61(Wide s, int e) {            // m*2^e <= s*2^e with |m| <= 2^61  (>> of a negative number is a floor)
  if (s == 0) return ZERO;
  int k = bits(s) - 61;
  if (k > 0) { s >>= k; e += k; }
  return {(int64_t)s, e};
}
static Num neg(Num a) { a.m = -a.m; return a; }

struct Sum {                                   // lower bound of a sum of products
  std::vector<Wide> v; std::vector<int> x; int top = INT32_MIN;
  void clear() { v.clear(); x.clear(); top = INT32_MIN; }
  void add(Num a, Num b) {                     // |product| < 2^124
    if (!a.m || !b.m) return;
    Wide p = (Wide)a.m * b.m; int e = a.e + b.e;
    v.push_back(p); x.push_back(e);
    if (bits(p) + e > top) top = bits(p) + e;
  }
  void add(Num a) { add(a, ONE); }
  Num low() {                                  // unit 2^u, u = top-108: every term is <= 2^108 units, at most 2^17 terms
    if (v.empty()) return ZERO;
    if (v.size() > (1u << 17)) { puts("REFUSED too many terms"); exit(1); }
    int u = top - 108; Wide s = 0;
    for (size_t i = 0; i < v.size(); i++) {
      int d = x[i] - u; Wide p = v[i];
      if (d >= 0) p *= (Wide)1 << d; else if (d <= -126) p = p < 0 ? -1 : 0; else p >>= -d;
      s += p;
    }
    return floor61(s, u);
  }
};
