"""Optional reconstruction of witness centers. Verification never imports this."""
from check import point, dot, approximate_inverse, evaluate, D, I
from pathlib import Path

def fmt(value):
    d = abs(value.l)
    return ("-" if value.l < 0 else "") + str(d//D) + "." + str(d%D).zfill(70)[:44]

for line in Path("initial.txt").read_text().splitlines():
    tokens = line.split()
    k, m, s, c = map(int, tokens[:4])
    p = list(map(point, tokens[4:]))
    for _ in range(5):
        f, a = evaluate(p, k, s, c)
        b = approximate_inverse(a)
        q = [x-dot(row, f) for x, row in zip(p, b)]
        p = [point(str((x.l+x.u)//2)+"/"+str(D)) for x in q]
        p[1] = I(0,0)
    print(k, m, s, c, *(fmt(x) for x in p),flush=True)
