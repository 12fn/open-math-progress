"""Optional rediscovery of the traces. Neither verifier imports this script."""
from random import Random

rng = Random(342)
D = '135 235 245 124 134 348 128 178 127 237 367 136 156 456 468 678 238'.split()


def faces(generators):
    masks = {sum(1 << (int(i)-1) for i in f) for f in generators}
    return {i for i in range(1, 512) if any(i & f == i for f in masks)}


def name(i):
    return ''.join(str(j+1) for j in range(9) if i >> j & 1)


def solve(complex_faces):
    # Random greedy paths with restarts. Only immediate cofaces are needed here.
    while True:
        s = set(complex_faces)
        seq = []
        while len(s) > 1:
            free = []
            for i in sorted(s):
                cs = [i | (1 << j) for j in range(9)
                      if not i >> j & 1 and i | (1 << j) in s]
                if len(cs) == 1:
                    free.append((i, cs[0]))
            if not free:
                break
            a, b = rng.choice(free)
            s -= {a, b}
            seq.append(name(a) + '/' + name(b))
        if len(s) == 1:
            return seq


K = faces(D + ['1279', '1289', '1789'])
L = faces(['127', '128', '178'])
B = faces(D + [f+'9' for f in D if '1' in f])
print('D', *D)
print('extra 1279 1289 1789')
for label, family in zip('KLB', [K, L, B]):
    print(label, *solve(family))
