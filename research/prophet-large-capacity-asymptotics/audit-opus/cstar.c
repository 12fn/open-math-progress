/* Independent c* computation (auditor).  Free-boundary problem
 *   v(1,x)=x^+,  v = max(0, cont),  -v_t = v_xx/2 - c  in continuation.
 * Implicit Euler in time + Brennan-Schwartz (exact for one-sided stopping region x<b(t)).
 * Scaling: x=0 at time t is in continuation iff c*sqrt(1-t) < c*.  So locate the time t0 where
 * the free boundary b(t) crosses 0 and output c*sqrt(1-t0).  Avoids the t=0 singularity.
 * usage: cstar c L dx dt
 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
int main(int argc, char **argv) {
    double c = atof(argv[1]), L = atof(argv[2]), dx = atof(argv[3]), dt = atof(argv[4]);
    int N = (int)llround(2*L/dx);
    int nt = (int)llround(1.0/dt);
    dt = 1.0/nt;
    double *v = malloc((N+1)*sizeof(double)), *r = malloc((N+1)*sizeof(double)),
           *bp = malloc((N+1)*sizeof(double)), *x = malloc((N+1)*sizeof(double));
    for (int i=0;i<=N;i++){ x[i]=-L+i*dx; v[i]= x[i]>0? x[i]:0; }
    double al = dt/(2*dx*dx), A=-al, B=1+2*al, C=-al;
    double prevb = NAN, prevt = 1.0, t0 = NAN;
    for (int n=nt-1; n>=0; n--) {
        double t = n*dt, s = 1.0 - t;
        double top = L - c*s;            /* far-right Dirichlet: always continue */
        for (int i=1;i<N;i++) r[i] = v[i] - c*dt;
        /* eliminate from top */
        bp[N-1] = B; r[N-1] -= C*top;
        for (int i=N-1;i>1;i--) {
            double f = C/bp[i];
            bp[i-1] = B - f*A;
            r[i-1] -= f*r[i];
        }
        v[0]=0; v[N]=top;
        for (int i=1;i<N;i++) {
            double val = (r[i]-A*v[i-1])/bp[i];
            v[i] = val>0? val:0;
        }
        /* free boundary via sqrt interpolation */
        int i=1; while (i<N && v[i]<=0) i++;
        double b;
        if (i+1<N) {
            double s1=sqrt(v[i]), s2=sqrt(v[i+1]);
            b = x[i] - s1*dx/(s2-s1);
        } else b = NAN;
        if (!isnan(prevb) && isnan(t0) && prevb<0 && b>=0) {
            /* crossing between t (b>=0) and prevt (b<0), going backwards */
            t0 = t + (prevt-t)*b/(b-prevb);
        }
        prevb=b; prevt=t;
    }
    printf("c=%.6f dx=%.2e dt=%.2e  t0=%.9f  c*_est=%.9f   v(0,0)=%.3e\n",
           c, dx, dt, t0, c*sqrt(1-t0), v[(int)llround(L/dx)]);
    return 0;
}
