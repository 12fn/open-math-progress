"""T3: float adversarial search over general discrete laws vs float min of eq (9)."""
import random, math, sys
def online(k, lst):
    v = [0.0]*(k+1)
    for law in reversed(lst):
        v = [0.0]+[sum(p*max(v[j], x+v[j-1]) for x, p in law) for j in range(1, k+1)]
    return v
def prophet(k, lst):
    st = {(): 1.0}
    for law in lst:
        ns = {}
        for s, pr in st.items():
            for x, p in law:
                t = tuple(sorted(s+(x,), reverse=True)[:k])
                ns[t] = ns.get(t, 0.0)+pr*p
        st = ns
    return sum(pr*sum(s) for s, pr in st.items())
def decode(theta, h, s):
    lst = []; i = 0
    for _ in range(h):
        vals = [math.exp(theta[i+j]) for j in range(s)]; i += s
        w = [math.exp(theta[i+j]) for j in range(s+1)]; i += s+1  # +1 for atom at 0
        W = sum(w)
        lst.append([(0.0, w[0]/W)]+[(vals[j], w[j+1]/W) for j in range(s)])
    return lst
def r_gen(theta, k, h, s):
    lst = decode(theta, h, s)
    P = prophet(k, lst)
    return online(k, lst)[k]/P if P > 0 else 1
def rows_eval(theta, k, h):
    a = [1.0]+[0.0]*(k-1); U = []; i = 0
    for _ in range(h-1):
        z = [1/(1+math.exp(-theta[i+j])) for j in range(k-1)]; i += k-1
        q = [0.0]+sorted(z)+[1.0]
        U.append([(a[l], q[l+1]-q[l]) for l in range(k)])
        a = [1.0]+[a[j]+q[j]*(a[j-1]-a[j]) for j in range(1, k)]
    D = 1+prophet(k, U[::-1]) if U else 1
    return sum(a)/D
def climb(f, dim, rng, iters):
    best = None
    for rs in range(6):
        th = [rng.gauss(0, 2) for _ in range(dim)]; fv = f(th); sc = 1.0
        for it in range(iters):
            c = th[:]
            for j in rng.sample(range(dim), max(1, dim//4)): c[j] += rng.gauss(0, sc)
            fc = f(c)
            if fc < fv: th, fv = c, fc
            else: sc = max(0.01, sc*0.999)
        if best is None or fv < best: best = fv
    return best
if __name__ == "__main__":
    rng = random.Random(int(sys.argv[3]))
    k, h = int(sys.argv[1]), int(sys.argv[2]); s = 3
    g = climb(lambda t: r_gen(t, k, h, s), h*(2*s+1), rng, 2500 if k == 2 else 1200)
    r9 = climb(lambda t: rows_eval(t, k, h), (h-1)*(k-1), rng, 3000) if k > 1 else None
    print(f"k={k} h={h} general-law adversarial min={g:.6f}  eq(9) min={r9:.6f}  diff={g-r9:+.2e}", flush=True)
