"""Require acceptance before mutation and explicit rejection after mutation."""
from check import certificate, expected, parse, verify

def reject(rows, size, claim, fault):
    try:
        verify(rows, size, claim)
    except ValueError:
        return
    raise RuntimeError(f"accepted {fault} for n={size}")

for n, norm in expected.items():
    data = parse(certificate(n))
    verify(data, n, norm)
    reject(data, n, norm+1, "inflated cost")
    reject(data[:-1], n, norm, "deleted team")
    opponent = abs(data[0][0])-1
    data[0][0] *= -1
    reject(data, n, norm, "unilateral venue edit")
    data[opponent][0] *= -1
    reject(data, n, norm, "reciprocal venue edit")
    data = parse(certificate(n))
    data[0][1] = data[0][0]
    reject(data, n, norm, "duplicated game")
    data = [row[:n-1]+[-v for v in row[:n-1]] for row in parse(certificate(n))]
    reject(data, n, 0, "perfect mirror with reversed venues")
    print(f"n={n}: rejected six mutations")
