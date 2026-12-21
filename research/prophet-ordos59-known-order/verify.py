"""Exact checks of constants in proof.md. Only the standard library is needed."""
from fractions import Fraction as Rat
from math import comb, factorial, isqrt


def check(test, msg):
    if not test:
        raise ArithmeticError(msg)


def lam(k):
    if k == 4:
        return Rat(217, 1000)
    if k == 5:
        return Rat(192, 1000)
    return Rat(4**(k-1), k * comb(2*k, k))


def stein(k):
    b0 = 13
    def coeff(b):
        return sum(Rat((k-i)*(b-i)*factorial(k-1)*factorial(b-1),
                       factorial(i)*factorial(k+b-i)) for i in range(min(k, b)))
    c = [coeff(j) for j in range(1, b0+1)]
    M = 20
    z = [1]+[0]*(b0-1)
    for n in range(M*10+1):
        check(sum(x*y for x, y in zip(c, z)) <= lam(k)*M**n, (k, n))
        if n == M*10:
            check(max(c)*sum(z[:-1])+c[-1]*z[-1] <= lam(k)*M**n, k)
        w = [(M-1)*i+j for i, j in zip(z, [0]+z)]
        w[-1] += z[-1]
        z = w


# Lower Poisson masses. t is n/h and belongs to [0, 110000].
Q = 10**26
P = 10**12
V = 10**9


def masses(n, h):
    check(0 <= n <= 110000*h and h > 0, 'time range')
    if n == 0:
        return 0, [P]
    j = n//h
    w = [Q]
    while j > 0 and w[-1]:
        w.append((w[-1]*j*h)//n)
        j -= 1
    w.reverse()
    while w[-1]:
        w.append((w[-1]*n)//((j+len(w))*h))
    check(len(w) < 200000, 'mass length')
    norm = sum(w) + 10**12
    return j, [P*x//norm for x in w]


def deficit(k, n, h):
    start, pm = masses(n, h)
    return k*P - sum(min(k, i)*z for i, z in enumerate(pm, start))


def pack(xs):
    return int.from_bytes(b''.join(x.to_bytes(12, 'little') for x in xs), 'little')


def grid(k, eps, h, step, end):
    """Lower bound for k+1-Ck+U_{k-1}(0), rounding state values to units of 1/V."""
    check(0 < eps < 1 and 4 <= k <= 100000 and end % step == 0, k)
    C = 1+eps
    offset, pm = masses(step, h)
    kernel = pack(pm)
    radius = 5*(isqrt(k)+1)
    lo, vals = 0, []
    denom = C.denominator
    for n in range(end, -1, -step):
        begin = max(1, k-n//h-radius)
        stop = min(k, k-n//h+radius+1)
        D = deficit(k, n, h)
        out = (kernel*pack(vals)).to_bytes(12*(len(pm)+len(vals)), 'little')
        origin = lo+offset
        vals = []
        for m in range(begin, stop):
            a = 12*(m-origin)
            future = (int.from_bytes(out[a:a+12], 'little')//P) if a >= 0 else 0
            now = ((C.numerator*m*P-denom*D)*V)//(denom*P)
            vals.append(max(now, future))
        lo = begin
    return Rat(vals[k-1-lo], V)+1-k*eps


def sufficient(k):
    w = lam(k) if k < 64 else Rat(445, 1000)/Rat(isqrt(k*10**12), 10**6)
    e = max(w/(1-2*w), min(11*w/8, w*(1-2*w)/(1-8*w) if 8*w < 1 else 2*w))
    return w, e


def small(k, e):
    w = lam(k)
    C = 1+e
    check(w <= Rat(1, 4) and e >= 11*w/8 and 2*w+w/e <= 1, ('end', k))

    def df(n):
        j, pm = masses(n, 10**6)
        rem = Rat(P-sum(pm), P)
        f = Rat(sum(pm[:max(0, k-j)]), P)
        d = Rat(sum((k-i)*x for i, x in enumerate(pm[:max(0, k-j)], j)), P)
        return d, d+k*rem, f, f+rem

    l, u = 0, 2*k*10**6
    while l+1 < u:
        n = (l+u)//2
        d, D, f, F = df(n)
        if d+f > C:
            l = n
        else:
            u = n
    d, D, f, F = df(l)
    check(d+f > C, ('l', k))
    _, D, f, _ = df(u)
    check(D+df(u)[3] < C and f >= 2*w, ('u', k))
    if k < 9:
        n = l-650000
        _, D, f, _ = df(n)
        j, pm = masses(65, 100)
        check(j == 0, 'origin')
        exp_upper = Rat(P-sum(pm[1:]), P)
        check(D-C+exp_upper*F < e-w, ('early', k))
    check(2*w/f+w/(C-f) <= 1, ('cut', k))


def verify(report=None):
    for k in (4, 5):
        stein(k)
    check(lam(64)*8 < Rat(445, 1000), 'Wallis')
    k, tests = 4, 0
    while k < 100000:
        w, e = sufficient(k)
        if k <= 9:
            e = Rat([385, 337, 303, 278, 257, 241][k-4], 1000)
        if k < 64:
            small(k, e)
        else:
            check(w <= Rat(445, 8000) and 2*w+w/e <= 1, ('eps', k))
            check(e >= 11*w/8 or w/e+6*w/(1-2*w) <= 1, ('case', k))
        h = 10 if k < 10 else 1
        step = max(1, k//(60 if k < 300 else 20 if k < 1000 else 8))
        end = ((k+2*isqrt(k))*h//step)*step
        gap = grid(k, e, h, step, end)
        check(gap > 0, ('grid', k, gap))
        size = 1 if k < 64 else 1+gap//e
        if report is not None:
            report(k, e, step, h, end, gap, size)
        tests += 1
        k += size
    print('Passed capacities 4 through 99999 using', tests, 'stopping grids.')


if __name__ == '__main__':
    verify()
