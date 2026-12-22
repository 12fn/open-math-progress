/* Runge-Kutta (order 4) for X' = A X - a X o (B X), with trapezoid sums for the integrals.
   E = |X - q_w omega| and R = |X - q_lambda omega|, where the log-odds of q_mu are mu t - L.
   out: int E, int E^2, int R, int (q_lambda - q_w), int E^2 where |log-odds of q_lambda| > cut, sup R.
   The clock t starts at t0, so that adding a step to a huge time loses no digits. At most 16 nodes. */
#include <math.h>

static void rhs(int n, const double *A, const double *B, double a, const double *x, double *f) {
  for (int i = 0; i < n; i++) {
    double p = 0, q = 0;
    for (int j = 0; j < n; j++) { p += A[i * n + j] * x[j]; q += B[i * n + j] * x[j]; }
    f[i] = p - a * x[i] * q;
  }
}

void run(int n, const double *A, const double *B, double a, const double *om, double w, double lam,
         double L, double *x, double t0, double t1, double fast_step, double fast_end, double step,
         double cut, double *out) {
  double k1[16], k2[16], k3[16], k4[16], y[16], now[5], before[5] = {0}, sum[5] = {0};
  double t = 0, length = t1 - t0, uw = w * t0 - L, ul = lam * t0 - L, sup = 0, h = 0;
  int first = 1;
  for (;;) {
    double u = w * t + uw, l = lam * t + ul, qw = 1 / (1 + exp(-u)), ql = 1 / (1 + exp(-l)), e = 0, r = 0;
    for (int i = 0; i < n; i++) {
      double d = x[i] - qw * om[i];
      e += d * d;
      d = x[i] - ql * om[i];
      r += d * d;
    }
    now[0] = sqrt(e); now[1] = e; now[2] = sqrt(r); now[3] = ql - qw; now[4] = fabs(l) > cut ? e : 0;
    if (now[2] > sup) sup = now[2];
    if (!first) for (int i = 0; i < 5; i++) sum[i] += h * (now[i] + before[i]) / 2;
    for (int i = 0; i < 5; i++) before[i] = now[i];
    first = 0;
    if (t >= length) break;
    h = t < fast_end ? fast_step : step;
    rhs(n, A, B, a, x, k1);
    for (int i = 0; i < n; i++) y[i] = x[i] + h / 2 * k1[i];
    rhs(n, A, B, a, y, k2);
    for (int i = 0; i < n; i++) y[i] = x[i] + h / 2 * k2[i];
    rhs(n, A, B, a, y, k3);
    for (int i = 0; i < n; i++) y[i] = x[i] + h * k3[i];
    rhs(n, A, B, a, y, k4);
    for (int i = 0; i < n; i++) x[i] += h / 6 * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]);
    t += h;
  }
  for (int i = 0; i < 5; i++) out[i] = sum[i];
  out[5] = sup;
}
