"""Dense randomized check of (16) and an accurate check of the Stein constant (3)/(4)/(5)."""
import sys, numpy as np, mpmath as mp
from lemmas import lam, setup, vs, root, H

def stein_exact(k, lamv):
    # L(t)=d h/(t^2 pi_{k-1}); also direct max drop of the Stein solution f, high precision
    mp.mp.dps = 80
    worstL, worstdrop = 0, 0
    for t in [mp.mpf(x) for x in np.concatenate([np.geomspace(1e-4, 1, 60), np.linspace(1, 6*k+10, 400)])]:
        pi = lambda n: mp.e**(-t)*t**n/mp.factorial(n)
        d = sum((k-i)*pi(i) for i in range(k))
        h = mp.nsum(lambda n: (n-k)*pi(int(n)), [k+1, mp.inf]) if t < 1 else d - (k - t)
        L = d*h/(t**2*pi(k-1))
        worstL = max(worstL, L)
        # f from recurrence t f(n+1) - n f(n) = (n-k)^+ - h, f(0) arbitrary irrelevant: start at n=0 -> f(1) = -h/t
        f = {1: -h/t}
        for n in range(1, k+60):
            f[n+1] = (max(n-k, 0) - h + n*f[n])/t
        # forward recursion unstable for large n; use only n <= k+5
        drops = [f[n]-f[n+1] for n in range(1, k+3)]
        worstdrop = max(worstdrop, max(drops))
    return float(worstL), float(worstdrop), lamv

def dense(k, samples, seed):
    rng = np.random.default_rng(seed)
    C = root(k); lamv = lam(k)
    t, F, d = setup(k)
    nt = int(round((2*k+4)/H))
    worst = {m: -1e9 for m in range(1, k)}; arg = {}
    for s in range(samples):
        b = 0.0 if s % 5 == 0 else float(np.exp(rng.uniform(np.log(1e-5), np.log(2))))
        ip = int(rng.integers(1, int(1/H)+1)); p = ip*H
        if s % 3 == 0:
            ip = int(rng.integers(1, 200)); p = ip*H  # small p
        v0 = vs(k, C, b, t, F, d); v1 = vs(k, C, b+lamv*p*p, t, F, d)
        for m in range(1, k):
            U0m = C*m - d + b + v0[m]
            U1m = C*m - d + b + lamv*p*p + v1[m]
            U1m1 = C*(m-1) - d + b + lamv*p*p + v1[m-1]
            W = (1-p)*U1m[ip:ip+nt] + p*U1m1[ip:ip+nt] - U0m[:nt]
            # normalise by p^2 to see second-order margin
            j = W.argmax()
            if W[j]/p**2 > worst[m]:
                worst[m] = W[j]/p**2; arg[m] = (b, p, t[j], W[j])
    return C, worst, arg

if __name__ == '__main__':
    k = int(sys.argv[1]); n = int(sys.argv[2])
    if False:
        print('k', k, 'stein (sup L, max drop, lambda used) =', stein_exact(k, lam(k)), flush=True)
    C, worst, arg = dense(k, n, k)
    for m in worst:
        print(f'k={k} m={m}: max (W(p)-W(0))/p^2 = {worst[m]:+.3e}  at b,p,t,W = {arg[m]}', flush=True)
