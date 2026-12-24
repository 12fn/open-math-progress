"""The explicit words contain no five-antipower for k >= 14, with isl. Second route for ../lower.py."""

import itertools

from pinned import isl, need


def domain(t):
    return isl.Set("{[k,x,b] : " + t + "}")


def verify(r, pieces, delta):
    # piece (length, first letter, increment mod 2)
    S = domain(f"k>=14 and k%10={r} and x>=0 and b>=3 and x+5b<=6k+{delta}")
    start = "0"
    steps = []
    for size, first, inc in pieces:
        end = start + "+" + size
        steps.append((start, end, first, inc))
        start = end
    need((S & domain(f"{start}!=6k+{delta}")).is_empty(), "length")

    def bit(index, z):
        p = f"x+{index}b+t"
        return (
            "("
            + " or ".join(
                f"({lo}<={p}<{hi} and ({v}+{inc}*({p}-({lo})))%2={z})"
                for lo, hi, v, inc in steps
            )
            + ")"
        )

    # Retain a window only if every block pair differs somewhere.
    for i, j in [
        (0, 2),
        (2, 4),
        (0, 4),
        (1, 3),
        (0, 1),
        (0, 3),
        (1, 2),
        (1, 4),
        (2, 3),
        (3, 4),
    ]:
        if S.is_empty():
            break
        diff = " or ".join(
            "(" + bit(i, z) + " and " + bit(j, 1 - z) + ")" for z in range(2)
        )
        S = (S & domain(f"exists t : 0<=t<b and ({diff})")).coalesce()
    need(S.is_empty(), (r, S.sample_point()))


def zero(n):
    return (str(n), 0, 0)


T = ("2k-2", 0, 1)
U = ("2k-2", 1, 1)
Z = zero(2)
I = ("2", 1, 0)
for r in range(10):
    if r == 0:
        w = [Z, T, Z, T, Z, T, zero(3)]
    elif r == 5:
        w = [zero(4), T, Z, T, Z, T, Z]
    elif r % 2:
        w = [zero(8), ("2k-6", 0, 1), Z, T, Z, T, zero(1)]
    elif r == 6:
        w = [zero(3), T, I, T, I, T, ("2", 1, 1)]
    else:
        w = [("k+2", 0, 1), U, I, U, ("1", 1, 0), ("k+2", 1, 1)]
    verify(r, w, 3 + (r == 5))
    print("residue", r, "passed", flush=True)
for a in range(1, 5):
    for extra in itertools.product([0, 1], repeat=3):
        loose = [("1", z, 0) for z in extra]
        w = loose[: a - 1] + [zero(1)] + [("2k-1", 0, 1), zero(1)] * 3 + loose[a - 1 :]
        verify(5, w, 4)
    print("all exceptional choices for a =", a, "passed", flush=True)
