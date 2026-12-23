"""Small helpers: polynomials as coefficient lists, matrices of polynomials, rank modulo a prime."""
P31 = 2**31 - 1

def mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out

def add(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]

def matmul(A, B):
    out = []
    for row in A:
        line = []
        for j in range(len(B[0])):
            s = [0]
            for k, x in enumerate(row):
                s = add(s, mul(x, B[k][j]))
            line.append(s)
        out.append(line)
    return out

def transpose(A):
    return [list(c) for c in zip(*A)]

def trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a

def rank(rows, p=P31):
    """Rank of a matrix of whole numbers modulo the prime p."""
    basis = {}                              # pivot column -> row
    for row in rows:
        row = [x % p for x in row]
        for col in range(len(row)):
            if not row[col]:
                continue
            if col not in basis:
                inv = pow(row[col], -1, p)
                basis[col] = [x * inv % p for x in row]
                break
            f = row[col]
            row = [(x - f * y) % p for x, y in zip(row, basis[col])]
    return len(basis)
