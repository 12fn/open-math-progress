"""Independent mod-5 power-series toolkit (audit-opus). Imports nothing from the proof's files."""
from array import array

P5 = 5


def pent_terms(N):
    """Sparse f1 = prod (1-q^j) up to q^N: list of (exponent, coefficient) via Euler's pentagonal theorem."""
    out = [(0, 1)]
    k = 1
    while True:
        e1 = k * (3 * k - 1) // 2
        if e1 > N:
            break
        sgn = -1 if k % 2 else 1
        out.append((e1, sgn))
        e2 = k * (3 * k + 1) // 2
        if e2 <= N:
            out.append((e2, sgn))
        k += 1
    return out


BITS = 32


def pack(a):
    return int.from_bytes(array('I', a).tobytes(), 'little')


def unpack(x, n):
    b = x.to_bytes(4 * max(n, (x.bit_length() + 31) // 32), 'little')
    arr = array('I')
    arr.frombytes(b[:4 * n])
    return arr


def mul(a, b, N):
    """Product of two mod-5 series (nonneg residues), truncated at q^N."""
    a = a[:N + 1]
    b = b[:N + 1]
    x = pack(a) * pack(b)
    r = unpack(x, N + 1)
    res = [v % 5 for v in r]
    res += [0] * (N + 1 - len(res))
    return res


def spread(a, d, N):
    """a(q^d) truncated at q^N."""
    out = [0] * (N + 1)
    for i, v in enumerate(a):
        if i * d > N:
            break
        out[i * d] = v
    return out


_f1cache = {}


def f1_series(N):
    if N not in _f1cache:
        s = [0] * (N + 1)
        for e, c in pent_terms(N):
            s[e] = c % 5
        _f1cache[N] = s
    return _f1cache[N]


def f1pow(e, N):
    """f1^e mod 5 truncated at q^N, any integer e, via f1^(5a+b) = f1(q^5)^a f1^b (Frobenius)."""
    if N < 0:
        return []
    if e == 0 or N == 0:
        return [1] + [0] * N
    a, b = divmod(e, 5)
    inner = f1pow(a, N // 5) if a != 0 else [1] + [0] * (N // 5)
    res = spread(inner, 5, N)
    f = f1_series(N)
    for _ in range(b):
        res = mul(res, f, N)
    return res


def eta_quotient(exps, N):
    """prod_d f_d^{exps[d]} mod 5 up to q^N."""
    res = [1] + [0] * N
    for d, e in exps.items():
        if e == 0:
            continue
        s = spread(f1pow(e, N // d), d, N)
        res = mul(res, s, N)
    return res


def B_series(r, s, k, N):
    # (1.2): f2^{(3s-2r)k} / (f1^{2sk} f4^{(s-r)k})
    return eta_quotient({1: -2 * s * k, 2: (3 * s - 2 * r) * k, 4: -(s - r) * k}, N)


# ---------- exact integer series (small N) ----------
def int_mul(a, b, N):
    out = [0] * (N + 1)
    for i, x in enumerate(a[:N + 1]):
        if x:
            for j, y in enumerate(b[:N + 1 - i]):
                out[i + j] += x * y
    return out


def int_inv(a, N):
    assert a[0] == 1
    inv = [0] * (N + 1)
    inv[0] = 1
    for n in range(1, N + 1):
        inv[n] = -sum(a[k] * inv[n - k] for k in range(1, n + 1) if k < len(a))
    return inv


def int_B(r, s, k, N):
    """Exact integer coefficients from (1.2) by naive product expansion (no pentagonal trick)."""
    def fd(d):
        s_ = [1] + [0] * N
        for j in range(1, N // d + 1):
            new = s_[:]
            for i in range(N + 1 - d * j):
                new[i + d * j] -= s_[i]
            s_ = new
        return s_

    def pw(a, e):
        if e < 0:
            a = int_inv(a, N)
            e = -e
        res = [1] + [0] * N
        for _ in range(e):
            res = int_mul(res, a, N)
        return res
    f1, f2, f4 = fd(1), fd(2), fd(4)
    res = pw(f2, (3 * s - 2 * r) * k)
    res = int_mul(res, pw(f1, -2 * s * k), N)
    res = int_mul(res, pw(f4, -(s - r) * k), N)
    return res
