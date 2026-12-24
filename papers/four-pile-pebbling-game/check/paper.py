"""What the paper and the README print: the formula table (typed again from the paper), Table 1 and the small examples."""
from layers import layers, need, paired, partitions


def E(x):
    return x % 2 == 0


def O(x):
    return x % 2 == 1


def table(pattern, a, b, c, d, k):
    """The lines of the formula table, in the order of the paper."""
    r = (a, b, c, d)
    odd, even = k % 2 == 1, k % 2 == 0
    H = a == b and (c <= b or (E(d) and b + 2 <= c))
    u, v = a - b + c + d, a + b - c - d
    if pattern == "0000":
        return True
    if pattern == "1000":
        return a < d
    if pattern == "1100" and odd:
        return any([
            d == a + b + 1 and c == d,
            a + b <= d and d != a + b + 1 and a + 2 <= b + c,
            d < a + b and H,
            d < a + b and b < a and a + 2 <= c and (c == d or (E(c) and a <= b + d)),
            d < a + b and b < a and c <= a + 1 and a < d])
    if pattern == "1100":
        return any([
            a < d and (O(c) or a + b + 3 <= d or c == d),
            d <= a and H,
            d <= a and b < a and a + 2 <= c and O(c) and a <= b + d])
    if pattern == "2000":
        return any([
            a <= c and a == b,
            a <= c and O(b + k) and c <= a + d + 1 and c < b and a + 2 <= b,
            c < a and b != a + 1 and (c + d <= a or b <= a or O(b + k))])
    if pattern == "1110":
        return any([a + b + c + 4 <= d, r == (k - 1, k - 1, 0, 0) or r == (k, k, 1, 1)])
    if pattern == "2100":
        return any([
            b + c + d < a <= k - 2 and b < d,
            odd and b + c + d < a == k - 1 and c <= b + d + 1,
            odd and b + c + d < a == k and c <= b + d + 1 and b > 0 and d > 0,
            even and b + c + d < a == k - 1 and c + d <= b,
            even and b + c + d < a == k and d > 0 and c + d < b])
    if pattern == "3000":
        return any([
            a + c + 2 <= b + d,
            k + a <= b + d,
            c == k and d == 0 and (odd or a < k),
            r == (k - 1, k, 1, 0),
            odd and a >= k - 1 and a - k + 1 <= d and b + c + d <= k and b <= c + d + a - k + 1])
    if pattern == "1111":
        return any([a + b + c - d <= k - 3, c == d and a - b + c + d <= k - 3])
    if pattern == "2110":
        return r == (k - 1, 0, 0, 0)
    if pattern == "2200":
        return any([
            u < k and v < k and b < d and a == b,
            u < k and v < k and d <= b and (a + d != k - 2 or c <= b),
            u < k and v >= k and c == d,
            u >= k and a == b and a + b + c - d <= k - 3,
            u >= k and a == b and d <= 1 and d < b and b + d < c,
            u >= k and b < a and a - b + d <= 1 and a + 2 <= c])
    if pattern == "3100":
        return any([
            b <= a and b < d and a + b + c - d <= k - 3,
            b <= 1 and b < a and c == k and d == a + b + 1,
            r == (2, 0, k, 1) or r == (k - 1, 0, 1, 1),
            odd and r == (k, 0, k, 0),
            a + 2 <= b and a + 2 <= d and b + c + d <= k + a - 1
            and ((odd and c <= a + b + d + 2) or (even and a + c + d + 3 <= b)),
            k == 5 and r == (2, 2, 5, 5)])
    if pattern == "4000":
        return any([
            a == k and b >= 3 and c == d == 0,
            odd and r == (k, k, 1, 1),
            odd and a + 2 <= d and b + c + d <= k + a + 1 and b <= a + c + d + 2,
            odd and b == c == d == a + 2])
    if pattern == "3110":
        return any([
            2 <= a < k and b == c == d == 0,
            odd and (r == (k - 1, k, k, 0) or r == (k, 0, 0, 1)),
            k == 5 and r == (5, 1, 1, 1)])
    if pattern == "5000":
        return any([
            c == d == 0 and (a == b or a + 4 <= b or (b == 0 and a < k)),
            r == (2, 1, 1, 0) or r == (3, 1, 1, 1),
            odd and (r == (k, 1, 0, 0) or r == (k, 1, 1, 1))])
    if pattern in ("3111", "4110"):
        return r == (0, 0, 0, 0)
    if pattern == "5100":
        return r == (0, 0, 1, 1)
    return False


def quotient_sum(x, k):
    return sum(p // (k + 1) for p in x)


def moves(x, k):
    """All positions after one move, piles in decreasing order."""
    out = set()
    for i in range(4):
        for j in range(4):
            if i != j and x[i] >= k + 1:
                y = list(x)
                y[i] -= k + 1
                y[j] += k
                out.add(tuple(sorted(y, reverse=True)))
    return out


def first_kind(x, k):
    """Part (1) of the theorem on the losing positions. The total has parity opposite to k."""
    pattern = "".join(str(p // (k + 1)) for p in x)
    return paired(x) or table(pattern, *(p % (k + 1) for p in x), k)


patterns = {tuple(p) for s in range(8) for p in partitions(s, 4, s)}
need(len(patterns) == 38, "38 patterns")
print("quotient patterns with sum at most 7:", len(patterns))

for k in range(4, 10):
    count = [0, 0]
    for m, L in layers(k, 4, 8 * k + 7):
        for x in partitions(m, 4, m):
            need(quotient_sum(x, k) <= 7, "quotient sum")
            if (m + k) % 2:
                says = first_kind(x, k)
            else:
                says = not any(first_kind(y, k) for y in moves(x, k))
            need(says == (x in L), f"table, k={k}, position {x}")
            count[(m + k) % 2] += 1
    print(f"k={k}: printed table agrees with the game on all totals up to {8 * k + 7}, "
          f"{count[1]} positions by formula, {count[0]} by the test of one move")

for k, totals in (4, range(27, 38, 2)), (5, range(38, 49, 2)):
    print(f"Table 1, k={k}: total, positions, losing, unpaired losing")
    for m, L in layers(k, 4, max(totals)):
        if m in totals:
            others = sorted(x for x in L if not paired(x))
            print("  ", m, sum(1 for _ in partitions(m, 4, m)), len(L), len(others), others if len(others) < 6 else "")

for k in range(4, 13, 2):
    for m, L in layers(k, 4, 7 * k + 7):
        if m == 7 * k + 5:
            need((6 * k + 5, k, 0, 0) in L, "last losing position")
    need(not L, "threshold")
print("even k = 4 to 12: (6k+5, k, 0, 0) is losing, and no position of total 7k+7 is")

# README: k = 2, take three pebbles and put two on another pile
L = dict(layers(2, 4, 21))
print("k=2, moves from (3,3,0,0):", {y: sorted(z for z in moves(y, 2) if paired(z)) for y in sorted(moves((3, 3, 0, 0), 2))})
need((3, 3, 0, 0) in L[6] and not moves((2, 2, 0, 0), 2), "README example")
need(all(L[m] for m in range(21)) and not L[21], "k=2 threshold")
print("k=2: (3,3,0,0) is losing. Losing positions of total 19:", sorted(L[19]), " of total 21:", sorted(L[21]))
