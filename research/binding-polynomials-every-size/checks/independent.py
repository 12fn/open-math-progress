"""Independent exact check for n=6. No conjugacy reduction or elimination."""
from itertools import permutations, product
from math import factorial


def signed_count(n):
    perms = list(permutations(range(n)))
    signs = []
    for p in perms:
        signs.append((-1)**sum(p[i] > p[j] for i in range(n) for j in range(i+1,n)))
    # At each row a determinant term selects I, P, or Q.
    # For each P and choice of rows taking Q, store signed counts as a
    # function of the partial permutation prescribed by Q on just those rows.
    table = {}
    for mask in range(1 << n):
        table[mask] = [i for i in range(n) if mask >> i & 1]
    total = 0
    for p in perms:
        sums = [{} for _ in table]
        for perm, sign in zip(perms, signs):
            choices = [[2] + ([0] if i == j else []) + ([1] if p[i] == j else [])
                       for i, j in enumerate(perm)]
            for labels in product(*choices):
                mask = sum(1 << i for i, x in enumerate(labels) if x == 2)
                key = tuple(perm[i] for i in table[mask])
                s = sums[mask]
                s[key] = s.get(key, 0) + sign
        for q in perms:
            value = sum(s.get(tuple(q[i] for i in table[m]), 0)
                        for m, s in enumerate(sums))
            if value % 3:
                raise ArithmeticError(value)
            total += abs(value)
    assert total == 3 * (1, 6, 54, 1128, 34200, 1315440)[n-1]
    print(n, total//3, 2*factorial(n)*total, flush=True)


if __name__ == "__main__":
    for n in range(1,7):
        signed_count(n)
