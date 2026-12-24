// A test of Sections 5 and 6 of the paper for one N, not a part of the proof: with the choice tau = c = 1/100, J = floor(1.53 P)
// of the hand proof, the two claims
//     h^3 - h t - kappa >= -(1/2) q^2        and        e^x h + e^x (h^2 - t) >= -(1/2) e^x q - (1/4) e^x q^2
// are tested at every degree i < 7N, with lower bounds in integers. Input as for cert.cpp.
#include "num.h"

struct Series { std::vector<Num> lo, hi; };    // lo_i <= coefficient <= hi_i
static int M;                                  // last degree
static Num ceil61(Wide s, int e) { return neg(floor61(-s, e)); }

static void add_low(Sum &s, Num a, Num b, Num c, Num d) {   // adds a lower bound of x*y for a <= x <= b, c <= y <= d
  if (a.m >= 0) s.add(c.m >= 0 ? a : b, c);
  else if (b.m <= 0) s.add(d.m >= 0 ? a : b, d);
  else { if (d.m > 0) s.add(a, d); if (c.m < 0) s.add(b, c); }
}
static Series mul(const Series &a, int from_a, const Series &b, int from_b) {   // the series start at degrees from_a, from_b
  Series r{std::vector<Num>(M + 1, ZERO), std::vector<Num>(M + 1, ZERO)};
  Sum s, t;
  for (int i = from_a + from_b; i <= M; i++) {
    s.clear(); t.clear();
    for (int k = from_a; k <= i - from_b; k++) {
      add_low(s, a.lo[k], a.hi[k], b.lo[i - k], b.hi[i - k]);
      add_low(t, neg(a.hi[k]), neg(a.lo[k]), b.lo[i - k], b.hi[i - k]);
    }
    r.lo[i] = s.low(); r.hi[i] = neg(t.low());
  }
  return r;
}
static Num quotient(Num a, int d, bool lower) {   // a/d for a >= 0
  Wide s = (Wide)a.m << 20;
  return lower ? floor61(s / d, a.e - 20) : ceil61((s + d - 1) / d, a.e - 20);
}
static Series term(const Series &r, int N, int k, int b, int last) {   // (1/100) p^k (exp(b x) cut after degree "last")
  Series t{std::vector<Num>(M + 1, ZERO), std::vector<Num>(M + 1, ZERO)};
  Num lo = quotient(ONE, 100, true), hi = quotient(ONE, 100, false);
  for (int i = 0; i < k; i++) {
    lo = floor61((Wide)lo.m * r.lo[N].m, lo.e + r.lo[N].e);
    hi = ceil61((Wide)hi.m * r.hi[N].m, hi.e + r.hi[N].e);
  }
  for (int j = 0; j <= last && k * N + j <= M; j++) {
    if (j) { lo = quotient(floor61((Wide)lo.m * b, lo.e), j, true); hi = quotient(ceil61((Wide)hi.m * b, hi.e), j, false); }
    t.lo[k * N + j] = lo; t.hi[k * N + j] = hi;
  }
  return t;
}

int main() {
  int N, I;
  if (scanf("%d %d", &N, &I) != 2 || I < 7 * N - 1) return 2;
  M = 7 * N - 1;
  Series h, r;
  for (int i = 0; i <= I; i++) {
    long long a, b, c, d; int e, g;
    if (scanf("%lld %lld %d %lld %lld %d", &a, &b, &e, &c, &d, &g) != 6) return 2;
    h.lo.push_back({a, e}); h.hi.push_back({b, e}); r.lo.push_back({c, g}); r.hi.push_back({d, g});
  }
  Series t = term(r, N, 2, 2, M), kappa = term(r, N, 3, 3, 153 * (N + 1) / 100), q = t, d2;
  Sum s;
  const Num half = {1, -1}, quarter = {1, -2};
  for (int i = 0; i <= M; i++) {
    s.clear(); s.add(t.lo[i], half); s.add(kappa.lo[i], half); q.lo[i] = s.low();
    s.clear(); s.add(neg(t.hi[i]), half); s.add(neg(kappa.hi[i]), half); q.hi[i] = neg(s.low());
  }
  Series h2 = mul(h, N, h, N), h3 = mul(h2, 2 * N, h, N), ht = mul(t, 2 * N, h, N), q2 = mul(q, 2 * N, q, 2 * N);
  Series eq = mul(q, 2 * N, r, 0), eq2 = mul(q2, 4 * N, r, 0), d1 = mul(h, N, r, 0), v = h2;
  for (int i = 0; i <= M; i++) {
    s.clear(); s.add(h2.lo[i]); s.add(neg(t.hi[i])); v.lo[i] = s.low();
    s.clear(); s.add(neg(h2.hi[i])); s.add(t.lo[i]); v.hi[i] = neg(s.low());
  }
  d2 = mul(v, 2 * N, r, 0);
  int bad1 = 0, bad2 = 0;
  for (int i = 0; i <= M; i++) {
    s.clear(); s.add(h3.lo[i]); s.add(neg(ht.hi[i])); s.add(neg(kappa.hi[i])); s.add(q2.lo[i], half);
    bad1 += s.low().m < 0;
    s.clear(); s.add(d1.lo[i]); s.add(d2.lo[i]); s.add(eq.lo[i], half); s.add(eq2.lo[i], quarter);
    bad2 += s.low().m < 0;
  }
  printf("N %d, degrees 0..%d: first claim open at %d degrees, second claim open at %d\n", N, M, bad1, bad2);
  return bad1 || bad2;
}
