"""Direct checks with literal strings: the local search for period three, and the explicit avoiding words.
Every start and every block length is tested. No packages."""
import sys
from itertools import product


def need(ok, what):
    if not ok:
        sys.exit("FAILED: " + str(what))


def antipower(w):
    for b in range(1, len(w) // 5 + 1):
        for i in range(len(w) - 5 * b + 1):
            if len({w[j:j + b] for j in range(i, i + 5 * b, b)}) == 5:
                return True
    return False


def power(w, k):
    for b in range(1, len(w) // k + 1):
        for i in range(len(w) - k * b + 1):
            if w[i:i + k * b] == w[i:i + b] * k:
                return True
    return False


def avoids(w, k):
    return not power(w, k) and not antipower(w)


def witness(k):
    """An avoiding word of length 6k+3, or 6k+4 if k = 5 mod 10."""
    t, u, i = "01" * (k - 1), "10" * (k - 1), k % 10
    if k in (11, 13):
        return t + "00" + t + "00" + t + "00000"
    if i == 0:
        return "00" + t + "00" + t + "00" + t + "000"
    if i == 5:
        return "0000" + t + "00" + t + "00" + t + "00"
    if i in (1, 3, 7, 9):
        return "0" * 8 + "01" * (k - 3) + "00" + t + "00" + t + "0"
    if i == 6:
        return "000" + t + "11" + t + "11" + t + "10"
    return "01" * (k // 2 + 1) + u + "11" + u + "1" + "10" * (k // 2 + 1)


def family(k):
    """The 64 words of the theorem."""
    core = "0" + ("01" * (k - 1) + "00") * 3
    words = [p[:a - 1] + core + p[a - 1:] for a in range(1, 5) for p in map("".join, product("01", repeat=3))]
    return words + [w.translate(str.maketrans("01", "10")) for w in words]


def period_three():
    def suffix_ok(w):
        return all(len({w[i:i + b] for i in range(len(w) - 5 * b, len(w), b)}) < 5 for b in range(1, len(w) // 5 + 1))
    level = [z * 5 + ("1" if z[0] == "0" else "0") for z in ("001", "010", "100")]
    for _ in range(59):
        level = [w + c for w in level for c in "01" if suffix_ok(w + c)]
    need(len(level) == 9 and all(len(w) == 75 for w in level), "number of survivors")
    need(all(w[16:-3] == w[19:] and len(set(w[-3:])) == 2 for w in level), "period three")
    print("period three: 9 extensions by 59 letters, all of least period three after the wrong letter")


if __name__ == "__main__":
    period_three()
    ks = list(range(10, 41)) + [45, 55, 65, 75, 85, 95, 105]
    for k in ks:
        w = witness(k)
        need(len(w) == 6 * k + 3 + (k % 10 == 5) and avoids(w, k), "witness %d" % k)
    print("explicit words avoid both patterns for k = 10..40 and", *ks[31:])
    for k in (15, 25, 35, 55):
        words = family(k)
        need(len(set(words)) == 64 and all(len(w) == 6 * k + 4 for w in words), "64 words")
        need(all(avoids(w, k) for w in words), "family %d" % k)
        need(min(words) == witness(k), "least word %d" % k)
        need(not any(avoids(w + c, k) or avoids(c + w, k) for w in words for c in "01"), "extension %d" % k)
        print("k = %d: 64 words, all avoid both patterns, none can be extended, least word as stated" % k)
