"""Find the maximum. A bit in S stands for an input occupied by a smaller key."""
import json
from pathlib import Path

gates = json.loads(Path("sources/Sort_LS_17_71_12.json").read_text())["nw"]
n = 17
# wire x occupied by the next key, among smaller keys in mask m.
# For a gate meeting x, route it according to the other input's class.
# Otherwise propagate the bits of m by a Boolean comparator.
def weight(m, x):
    cost = 0
    for a, b in gates:
        if x == a:
            if m >> b & 1:
                m ^= (1 << a) | (1 << b)
                x = b
        elif x == b:
            if not (m >> a & 1):
                x = a
                cost += 1
        elif m >> b & 1 and not (m >> a & 1):
            m ^= (1 << a) | (1 << b)
    return cost

def search():
    best = bytearray(1 << n)
    take = bytearray(1 << n)
    for t in range(1, 1 << n):
        bits = t
        while bits:
            bit = bits & -bits
            bits -= bit
            s = t ^ bit
            i = bit.bit_length() - 1
            v = best[s] + weight(s, i)
            if v >= best[t]:
                best[t] = v
                take[t] = i
    p = [None] * n
    s = (1 << n) - 1
    for k in reversed(range(n)):
        p[take[s]] = k
        s ^= 1 << take[s]
    print(best[-1], p)
    Path("cert/potential.bin").write_bytes(best)
    Path("cert/witness.txt").write_text(" ".join(map(str, p))+"\n")

if __name__ == "__main__":
    search()
