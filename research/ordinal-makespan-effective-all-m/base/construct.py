"""Rebuild the finite test families and the prefix certificates. No solver."""
from itertools import islice
from json import dumps
from pathlib import Path

N = 60000


def build(m):
    rows = {}

    def record(tag, denominator, *blocks):
        rows[tag] = [denominator, *[[size, v] for size, v in blocks if sum(v)]]

    def grid(tag, i, k):
        # Head U_i, F if i == 0, H if i == m.
        if i == m:
            top = [2] + [1] * (m - 1)
            active = m - 1
            scale = 2
        else:
            top = [1] * i + [0] * (m - i)
            active = m - i
            scale = 1
        base, extra = divmod(k - sum(top), active)
        slots = max(1, base + (extra > 0))
        q = slots * scale
        used = [base + (j < extra) for j in range(active)]
        counts = [0] * (m - active) + used
        free = [0] * (m - active) + [slots - x for x in used]
        r = sum(free)
        if r == 0:
            record(tag, q, (slots, top), (1, counts))
            return
        # Each leftover slot admits N/r small jobs. Omit k of them.
        tail = [a * N // r for a in free]
        tail[tail.index(max(tail))] -= k
        record(tag, q * N, (slots * N, top), (N, counts), (r, tail))

    record("start", 1, (1, [1] * m))
    if m == 5:
        record("twice", 2, (1, [2] * m))
    record(f"pair{m-1}", 2, (2, [1] * (m-1) + [0]), (1, [0] * (m-1) + [2]))
    for i in [*range(1, m-1), 0, m]:
        grid(f"tail{i}", i, m+1 if i == m else i)
    if m == 4:
        for i in (1, 0, m):
            grid(f"eleven{i}", i, 11)
        for k in (35, 69):
            grid(f"k{k}flat", 0, k)
            grid(f"k{k}half", 4, k)
            t = k - 11
            record(f"k{k}split", 5*t, (5*t, [1,1,0,0]), (t, [0,0,5,4]), (1, [0,0,0,t]))
        record("both", 34, (34, [1,0,0,0]), (2, [0,12,11,11]), (1, [0,10,12,12]))
    else:
        for k in (27, 106):
            for i in (2, 3, 0, 5):
                grid(f"k{k}i{i}", i, k)
        for tag, factor, tail in (("split", N, N-27), ("last", 79, 79)):
            record(tag, 35*factor, (35*factor, [1,0,0,0,0]), (6*factor, [0,5,4,0,0]),
                   (5*factor, [0,1,2,7,7]), (1, [0,0,tail,0,0]))
    return rows


def ranks(m):
    """Yield successive machine numbers starting with the largest job."""
    rules = {
        4: [([1],5,34), ([2,7,11],7,34), ([],49,136), ([4,5],5,17)],
        5: [([1,10,19,27],1,10), ([2],23,150), ([3],23,100),
            ([],73,250), ([5,6],23,100)]
    }[m]
    counts = [0] * m
    k = 0
    while True:
        k += 1
        for i, (jumps, h, d) in enumerate(rules):
            elapsed = max(0, k - jumps[-1]) if jumps else k
            cap = sum(k >= j for j in jumps) + elapsed*h//d
            if counts[i] < cap:
                counts[i] += 1
                yield i+1
                break
        else:
            raise ValueError(f"uncovered rank {k}")


def certificate(m):
    stop = 146 if m == 4 else 1526
    word = "".join(map(str, islice(ranks(m), stop)))
    lines = [f'    "{tag}": {dumps(v)}' for tag, v in build(m).items()]
    return ('{\n  "schedule": "' + word + '",\n  "instances": {\n'
            + ',\n'.join(lines) + '\n  }\n}\n')


if __name__ == "__main__":
    for m in (4, 5):
        Path(f"cert{m}.json").write_text(certificate(m))
