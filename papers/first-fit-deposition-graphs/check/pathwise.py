"""Formula (3) in the proof of Theorem 5, without probability: on four sites, layer r is {1,4} exactly if Y_r is a strict new maximum.
Tested for every arrival order of 9 cars (all layers that are complete up to r), and for long random orders with unequal rates."""
import itertools
import random

BLOCK = {1: 0b0011, 2: 0b0111, 3: 0b1110, 4: 0b1100}


def verify(cars):
    "Returns the number of layers tested, and how many of them are {1,4}"
    layers, left, right = [], [], []
    for x in cars:
        (left if x < 3 else right).append(x)
        for r, used in enumerate(layers):
            if not used & BLOCK[x]:
                layers[r] |= 1 << (x - 1)
                break
        else:
            layers.append(1 << (x - 1))
    y = top = outer = tested = 0
    for r, used in enumerate(layers):
        if any(not used & b for b in BLOCK.values()):    # still open for some car
            break
        assert used in (0b0101, 0b1010, 0b1001)
        y += (left[r] == 1) - (right[r] == 3)
        assert (used == 0b1001) == (y > top), cars
        top = max(top, y)
        outer += used == 0b1001
        assert outer == top
        tested += 1
    return tested, outer


total = [0, 0]
for cars in itertools.product((1, 2, 3, 4), repeat=9):
    a, b = verify(cars)
    total[0] += a
    total[1] += b
print(f"all {4**9} orders of 9 cars: {total[0]} complete layers, {total[1]} of them are {{1,4}}, no mismatch")

rng = random.Random(1306)
for rates in ((1, 1, 1, 1), (3, 1, 1, 2), (1, 5, 2, 1), (4, 1, 1, 4)):
    sites = [x for x in (1, 2, 3, 4) for _ in range(rates[x - 1])]
    total = [0, 0]
    for _ in range(400):
        a, b = verify([sites[int(rng.random() * len(sites))] for _ in range(300)])
        total[0] += a
        total[1] += b
    p, q = rates[0] / (rates[0] + rates[1]), rates[2] / (rates[2] + rates[3])
    print(f"rates {rates}: {total[0]} complete layers, share of {{1,4}} {total[1] / total[0]:.4f}, limit for high layers max(p-q,0) = {max(p - q, 0):.4f}, no mismatch")
print("pathwise: ok")
