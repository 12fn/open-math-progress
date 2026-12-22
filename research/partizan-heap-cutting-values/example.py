"""Who wins? Plain search through all moves, for collections of heaps. No values are used.
The answer is compared with the rule in the README."""
from functools import lru_cache


def parts(n, m, low=1):
    if m == 1:
        if n >= low:
            yield (n,)
        return
    for a in range(low, n // m + 1):
        for rest in parts(n - a, m - 1, a):
            yield (a,) + rest


def solver(B):
    cuts = {"L": (1,), "R": tuple(sorted(B))}

    @lru_cache(None)
    def mover_wins(heaps, who):
        """The player who cannot move loses."""
        other = "R" if who == "L" else "L"
        for i, n in enumerate(heaps):
            if i and heaps[i - 1] == n:
                continue
            for c in cuts[who]:
                for new in parts(n, c + 1):
                    after = tuple(sorted(x for x in heaps[:i] + heaps[i + 1:] + new if x > 1))
                    if not mover_wins(after, other):
                        return True
        return False

    def winner(heaps):
        h = tuple(sorted(x for x in heaps if x > 1))
        left, right = mover_wins(h, "L"), mover_wins(h, "R")
        return {(1, 1): "first", (0, 0): "second", (1, 0): "Left", (0, 1): "Right"}[left, right]
    return winner


def rule(heaps, d):
    m = sum((n - 1) // d for n in heaps) if d else 0
    odd = sum(n % 2 == 0 for n in heaps) % 2          # odd number of even heaps?
    if m == 0:
        return "first" if odd else "second"
    return "first" if m == 1 and odd else "Right"


if __name__ == "__main__":
    win = solver({1, 4})
    print("Left cuts in 2, Right cuts in 2 or 5. Winner for one heap of 1, 2, ..., 12:")
    print(" ", ", ".join("%d %s" % (n, win((n,))) for n in range(1, 13)))
    for h in [(5, 2), (5, 5), (5, 6), (5, 5, 2), (2, 4), (3, 3), (1, 5)]:
        print("  heaps", *h, "->", win(h))
    count = 0
    for B in [{1}, {1, 2}, {1, 3}, {1, 4}, {1, 3, 4}, {1, 6}, {1, 3, 5, 6}, {1, 4, 6, 7}]:
        d = min((c for c in B if c % 2 == 0), default=None)
        win = solver(B)
        for size in range(2, 17):
            for m in range(1, size // 2 + 1):
                for h in parts(size, m, 2):
                    assert win(h) == rule(h, d), (B, h)
                    count += 1
    print(count, "collections of heaps (at most 16 tokens, 8 lists of cuts): the rule is right")
