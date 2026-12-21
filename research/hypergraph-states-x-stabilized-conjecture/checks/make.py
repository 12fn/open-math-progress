"""Generate exact per-string Walsh numerators by successive polynomial division."""
import json
from math import comb


def record(r, ell):
    d = 1 << r
    n = d * ell + d // 2
    mask = d // 2 + 1
    signs = [-1 if k & mask == mask else 1 for k in range(n + 1)]
    polynomial = [comb(n, k) for k in range(n + 1)]
    coeffs = []
    for m in range(n + 1):
        # Polynomial is (1+z)^(n-m) (1-z)^m.
        coeffs.append(sum(a * b for a, b in zip(polynomial, signs)))
        if m == n:
            break
        prev = 0
        for i in range(n + 1):
            nxt = polynomial[i] - prev
            polynomial[i] = nxt - prev
            prev = nxt
        if prev:
            raise ArithmeticError("inexact division")
    return [r, n, max(range(n+1), key=lambda k: abs(coeffs[k])), coeffs]


if __name__ == "__main__":
    rows = [record(r, ell) for r in range(4, 9)
            for ell in range(1, (400 - 2**(r-1)) // 2**r + 1)]
    print(json.dumps(rows, separators=(',', ':')))
