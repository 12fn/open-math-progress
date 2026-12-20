"""Direct 0/1 coefficients, independent 12-bit strip DP, and witness mean."""
import collections
from pathlib import Path
import sys


def demand(ok, message):
    if not ok:
        raise ValueError(message)


def maximum(terms, strip):
    # Visit the 13 successive cross sections of size three.
    # If p < q, only the 12 positions immediately before q can interact with q.
    ix = {p: k for k, p in enumerate(strip)}
    fields = [0]*39
    nbr = [[] for _ in strip]
    for i, j, v in terms:
        if i == 169:
            fields[ix[j]] += v
        else:
            a, b = sorted([ix[i], ix[j]])
            demand(b - a <= 12, "edge span")
            nbr[b].append((1 << (b-a-1), v))
    # State k at a boundary encodes the most recently chosen 12 bits, newest low.
    # Start with the empty assignment, padded by zeros on the left.
    values = [0]
    for field, prev in zip(fields, nbr):
        out = [-10**30]*min(4096, len(values)*2)
        for k, val in enumerate(values):
            step = field
            for bit, v in prev:
                step += v if bit & k else -v
            z = (k % 2048)*2
            out[z] = max(out[z], val - step)
            out[z+1] = max(out[z+1], val + step)
        values = out
    return max(values)


def check(path):
    it = iter(Path(path).read_text(encoding="ascii").splitlines())

    def row():
        return tuple(map(int, next(it).split()))

    count, = row()
    shifts = {}
    for _ in range(count):
        a, b, w = row()
        demand(0 <= b <= a and 1 <= a+b <= 4 and w > 0, "shift")
        for dx in range(5):
            for dy in range(-4 if dx else 1, 5):
                if sorted((dx, abs(dy))) == [b, a]:
                    demand((dx, dy) not in shifts, "duplicate shift")
                    shifts[dx, dy] = 4*w
    total = sum(shifts.values())
    demand(len(shifts) == 20 and total == 100000000, "shift count or weight")
    # Expected polynomial in the pixel bits has no constant, field total at
    # every pixel and a negative edge coefficient for each nonzero weight.
    poly = collections.Counter()
    for p in range(169):
        x, y = divmod(p, 13)
        poly[p, p] -= total
        for (dx, dy), w in shifts.items():
            if 0 <= y+dy < 13 and x+dx < 13:
                poly[p, p+13*dx+dy] += w
    const = 0
    maxima = []
    for t in range(2):
        for offset in range(11):
            a, b, k = row()
            demand((a, b) == (t, offset) and 1 <= k <= 800, "strip")
            strip = [13*y+x if t else 13*x+y
                     for x in range(13) for y in range(offset, offset+3)]
            terms = []
            for _ in range(k):
                i, j, v = row()
                demand(0 <= j < i <= 169 and abs(v) <= 100000000, "term")
                terms.append((i, j, v))
                if i == 169:
                    const -= v
                    poly[j, j] += 2*v
                else:
                    const += v
                    poly[j, j] -= 2*v
                    poly[i, i] -= 2*v
                    poly[j, i] += 4*v
            maxima.append(maximum(terms, strip))
    demand(next(it, None) is None, "trailing data")
    demand(not any(poly.values()), "coefficient mismatch")
    slack = sum(maxima)-const-58*total
    print("Strip maxima", *maxima)
    print("Offset", -const, "weight", total, "slack", slack)
    demand((-const, total, slack) == (4840862500, 100000000, 18266504), "totals")
    from verify import compute
    corr = compute(Path("certificates/13.grid").read_text().splitlines())
    score = sum(v*(corr[0, 0]-corr[h]) for h, v in shifts.items())
    demand(score == 5800950000, "weighted score")
    demand(sum(maxima)-const < 59*total, "upper bound")
    print("Weighted witness", score, "and universal upper", sum(maxima)-const, "in units of 1/100000000")
    return maxima


if __name__ == "__main__":
    check(sys.argv[1] if len(sys.argv) > 1 else "certificates/strips")
