"""Produce the certificates by the APA Theorems 3.1 and 4.1 insertion operator."""
from collections import Counter
from math import comb, factorial
from pathlib import Path

END = 64
DETAIL = 30
OUT = Path("certificates")
# Each multiplicity has its own digit. Adding a part adds one to its digit.
unit = [0] + [128**i for i in range(END)]


def decode(key):
    a = []
    i = 1
    while key:
        key, k = divmod(key, 128)
        a += [i] * k
        i += 1
    return tuple(a)


def successors(n, history):
    """For m=n-1, apply the operator to row m. Retain outputs without ones."""
    m = n - 1
    out = {}

    def emit(key, u, s):
        a, b = out.get(key, (0, 0))
        out[key] = (a + u, b + s)

    for key, (u, s) in history[m].items():
        groups = list(Counter(decode(key)).items())
        for p, (a, count) in enumerate(groups):
            h = key - unit[a]
            # (a) -> (j, a+1-j), j and a+1-j >= 2
            for j in range(2, (a+1)//2 + 1):
                b = a+1-j
                w = a * count * (1 if j == b else 2)
                emit(h + unit[j] + unit[b], w*u, w*s)
            # (a) -> (a+1)
            emit(h + unit[a+1], 0, s*a*a*count)
            # (a,b) -> (a+b+1), ordered pairs of different instances
            for q in range(p+1):
                b, other = groups[q]
                w = a*b*count*(other-1 if p == q else 2*other)
                if w:
                    emit(h - unit[b] + unit[a+b+1], w*u, 2*w*s)
    # An input with ones must consume all of them in this step.
    for key, (u, s) in history[m-1].items():
        emit(key + unit[2], 0, m*s)
        for a, count in Counter(decode(key)).items():
            w = m*2*a*count
            emit(key - unit[a] + unit[a+2], w*u, 2*w*s)
    if m >= 2:
        for key, (u, s) in history[m-2].items():
            w = 2*comb(m, 2)
            emit(key + unit[3], w*u, 2*w*s)
    for key, (u, s) in out.items():
        if u % m or s % m or s == 0:
            raise ArithmeticError((n, key, u, s))
        out[key] = u//m, s//m
    return out


def generate():
    OUT.mkdir(exist_ok=True)
    # Weight zero is just the convention used for the all-ones type.
    history = {0: {0: (1, 1)}, 1: {}}
    rows = {i: {} for i in range(264614, 264618)}
    with (OUT / "cycles.tsv").open("w") as f:
        f.write("n\tlengths\tunsigned\tsigned\n")
        for m in range(END+1):
            if m >= 2:
                history[m] = successors(m, history)
                history.pop(m-3, None)
            if m <= DETAIL:
                for a, (u, s) in sorted((decode(h), pair) for h, pair in history[m].items()):
                    for n in range(max(1, m), DETAIL+1):
                        b = (1,)*(n-m) + a
                        w = comb(n, m)
                        f.write(f"{n}\t{','.join(map(str,b))}\t{u*w}\t{s*w}\n")
            for i in rows:
                rows[i][m] = [0] * (1+(m//2 if i < 264616 else (m+1)//3))
            for key, (u, s) in history[m].items():
                a = decode(key)
                d = (m - sum(x%2 for x in a)) // 2
                e = (m - sum(x%3 == 1 for x in a) - sum(x%3 == 2 for x in a)//2 + 2)//3
                rows[264614][m][d] += u
                rows[264615][m][d] += s
                rows[264616][m][e] += u
                rows[264617][m][e] += s
            if m % 5 == 0 or m == END:
                print(f"processed n={m}", flush=True)
    for i, cores in rows.items():
        with (OUT / f"A{i}.txt").open("w") as f:
            for n in range(1, END+1):
                r = [0] * len(cores[n])
                for m in range(n+1):
                    for j, x in enumerate(cores[m]):
                        r[j] += comb(n,m)*x
                if sum(r) != factorial(n-1)*(1+i%2)**(n-1):
                    raise ArithmeticError((i, n))
                print(n, *r, file=f)


if __name__ == "__main__":
    generate()
