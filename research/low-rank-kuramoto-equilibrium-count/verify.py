"""Verify explicit lower bounds. No generator, counting formulas or dependencies."""
from pathlib import Path

HERE = Path(__file__).resolve().parent


def verify(n, r, bound, folder=HERE):
    # Vandermonde Gram matrix. Coordinates are indexed from 1 through n.
    V = {i: [i**k for k in range(r)] for i in range(1, n + 1)}
    K = {(i, j): sum(a*b for a, b in zip(V[i], V[j])) for i in V for j in V}
    chambers = set()
    by_size = [0] * n
    with open(Path(folder) / f"witnesses-{n}-{r}.txt", encoding="ascii") as data:
        for line_number, row in enumerate(data, 1):
            subset, *coords = map(int, row.split())
            if len(coords) != n or not (0 < subset < 2**n - 1 and subset % 2):
                raise ValueError(f"bad encoding on line {line_number}")
            S = [i for i in V if subset & (1 << (i-1))]
            T = [j for j in V if j not in S]
            x = dict(zip(S, coords[:len(S)], strict=True))
            y = dict(zip(T, coords[len(S):], strict=True))
            L = {j: sum(K[i, j]*x[i] for i in S) for j in T}
            u = {i: -sum(K[i, j]*y[j] for j in T) for i in S}
            # (x,L) dot (u,y) = 0. All products except the first are positive.
            if not (x[1] > 0 and u[1] < 0
                    and all(x[i]*u[i] > 0 for i in S if i != 1)
                    and all(L[j]*y[j] > 0 for j in T)):
                raise ValueError(f"failed sign test on line {line_number}")
            key = (subset, tuple(v > 0 for v in [*x.values(), *L.values()]))
            if key in chambers:
                raise ValueError(f"repeated chamber on line {line_number}")
            chambers.add(key)
            by_size[len(S)] += 1
    if 2 * len(chambers) != bound:
        raise ValueError("wrong number of certified chambers")
    print(f"({n},{r}) by size for 1 in S: {by_size[1:]}")
    print(f"{len(chambers)} distinct bounded chambers, "
          f"at least {bound} simple solutions including reverse partitions")


if __name__ == "__main__":
    verify(8, 2, 2060)
    verify(9, 3, 11862)
