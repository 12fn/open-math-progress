"""Certifies the analytic range: every k >= 2 with lambda >= 1 + 18/k (median) or 2 + 64/k (mode),
and lambda >= 1 for k >= 60, lambda >= 2 for k >= 200. For each case the best s0 of the list in bounds.py is used."""
from bounds import I, S0, NotProved, decay, decay_single, other_margins, require, sign_margin, sign_margin_uniform


def best(function, what):
    value = None
    for s0 in S0:
        try:
            x = function(s0)
        except NotProved:            # this s0 is not allowed; another one may be
            continue
        value = x if value is None or x > value else value
    require(value is not None and value > 0, what)
    return value


for q, name, last, first, num in ((-1, "median", 59, 1, 18), (1, "mode", 199, 2, 64)):
    signs, others, dec = [], [], []
    for k in range(2, last + 1):
        lam = first + I(num) / k
        signs.append((best(lambda s0: sign_margin(q, k, lam, s0), (name, k, "signs")), k))
        others.append((best(lambda s0: other_margins(q, k, lam, s0), (name, k, "Lemmas 9, 10")), k))
        dec.append((min(decay_single(q, k, lam, s0) for s0 in S0), k))
    require(min(dec)[0] > 0, (name, "decay"))
    print(f"{name}, k = 2..{last}, lambda >= {first} + {num}/k: {len(signs)} cases")
    (x, kx), (y, ky) = min(signs), min(others)
    print(f"   smallest margin of (5) {float(x):.4f} at k = {kx}, of Lemmas 9, 10 {float(y):.4f} at k = {ky}, of the decay {float(min(dec)[0]):.1f}")
    k, lam = last + 1, I(first)
    a = best(lambda s0: sign_margin_uniform(q, k, lam, s0), (name, "uniform signs"))
    b = best(lambda s0: other_margins(q, k, lam, s0), (name, "uniform Lemmas 9, 10"))
    d = min(decay(k, lam, s0) for s0 in S0)
    require(d > 0, (name, "uniform decay"))
    print(f"{name}, all k >= {k}, lambda >= {first}: margin of (5) {float(a):.4f}, of Lemmas 9, 10 {float(b):.4f}, of the decay {float(d):.1f}", flush=True)
print("ALL INEQUALITIES CERTIFIED")
