"""Exact generic complex Kuramoto counts. Run without arguments for tests."""
from hashlib import sha256
from math import comb
import sys


def contribution(p, q, r):
    """Simple branches on one ordered bipartition of sizes p,q."""
    return sum(comb(p-1, j) * comb(q-1, j) for j in range(min(r, p, q)))


def count(n, r):
    if n < 1 or r < 0:
        raise ValueError("requires n >= 1 and r >= 0")
    if n == 1:
        return 1
    if n <= 2*r + 1:
        return comb(2*n-2, n-1)
    return sum(comb(n, p) * contribution(p, n-p, r) for p in range(1, n))


def excess(p, q, r):
    """Direct coefficient in (8) of intersection.md, before simplifying to a binomial tail."""
    a, b = p-r-1, q-r-1
    return sum((-1)**(i+j) * comb(r+i-1, i) * comb(r+j-1, j)
               * comb(p+q-2, a-i) * comb(p+q-2-a+i, b-j)
               for i in range(a+1) for j in range(b+1))


# Table 2 of Coss et al., arXiv:1705.06568v2, has the generic numerical counts for
# n = 2..10 and r = 1..5. We do not copy it. This is the SHA-256 of its 45 entries,
# written as nine lines "n c1 c2 c3 c4 c5", each ended by a newline.
TABLE_2_SHA256 = "8ccc4da2629c5657cea2eec0ff5b271b34f1a6484e708eee9785206235e2a90f"
# The two entries that differ from the formula.
DIFFERENT = {(8, 2): 2056, (9, 3): 11860}


def is_table_2(cells):
    """Is this dictionary (n, r) -> count the published table?"""
    text = "".join(" ".join(map(str, [n, *(cells[n, r] for r in range(1, 6))])) + "\n"
                   for n in range(2, 11))
    return sha256(text.encode()).hexdigest() == TABLE_2_SHA256


def check():
    ours = {(n, r): count(n, r) for n in range(2, 11) for r in range(1, 6)}
    print(" n     r=1     r=2     r=3     r=4     r=5")
    for n in range(2, 11):
        print(f"{n:2}" + "".join(f"{ours[n, r]:8}" for r in range(1, 6)))
    if ours[8, 2] != 2060 or ours[9, 3] != 11862:
        raise ArithmeticError("unexpected value")
    if is_table_2(ours) or not is_table_2(ours | DIFFERENT):
        raise ArithmeticError("unexpected table comparison")
    print("Equal to Table 2 except (8,2): 2056 there, 2060 here, "
          "and (9,3): 11860 there, 11862 here.")
    checked = 0
    for n in range(2, 41):
        if count(n, 1) != 2**n - 2:
            raise ArithmeticError("rank one")
        for r in range(1, n+1):
            total, lost = 0, 0
            for p in range(1, n):
                c, e = contribution(p, n-p, r), excess(p, n-p, r)
                if c + e != comb(n-2, p-1):
                    raise ArithmeticError((n, p, r, c, e))
                total += comb(n, p) * c
                lost += comb(n, p) * e
                checked += 1
            if count(n, r) != total or total + lost != comb(2*n-2, n-1):
                raise ArithmeticError((n, r, total, lost))
    print(f"Matched {checked} contributions against direct excess coefficients through n=40.")
    for r in range(1, 101):
        deficits = [
            comb(2*r+2, r+1),
            2*(r+1)*comb(2*r+3, r+1),
            2*comb(r+2, 2)*comb(2*r+4, r+1) + ((r+1)**2+1)*comb(2*r+4, r+2),
        ]
        for n, loss in enumerate(deficits, 2*r+2):
            if comb(2*n-2, n-1) - count(n, r) != loss:
                raise ArithmeticError((n, r, loss))
    print("Checked the first three deficits through r=100.")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        check()
    elif len(sys.argv) == 3:
        print(count(int(sys.argv[1]), int(sys.argv[2])))
    else:
        raise SystemExit("Usage: python3 count.py [n r]")
