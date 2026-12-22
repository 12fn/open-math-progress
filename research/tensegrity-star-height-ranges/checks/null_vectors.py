"""Floating point. Compares two tests for stars with v = 1 and no centre member.

S is the matrix of the tension on all coordinates. The first test, as in Kawaguchi and Kawata
(2008), counts null vectors of S. The second takes the smallest value of x'Sx on the
first-order motions, without rigid motions. Only the second one changes at the critical height.
See PRIOR_WORK.md.
"""
import math
import numpy as np
from scipy.linalg import null_space


def critical(n):
    a = math.sin(math.pi / n) ** 2
    b = math.sin(math.pi * (n // 2) / n) ** 2
    return math.sqrt((1 - a) * (math.sqrt(1 + b * (b / a - 1)) - 1) / b)


def star(n, height):
    phi = math.pi / n
    s = math.sin(phi)
    turn = -math.pi / 2 - phi
    points = [(math.cos(2 * phi * i), math.sin(2 * phi * i), height) for i in range(n)]
    points += [(math.cos(2 * phi * i + turn), math.sin(2 * phi * i + turn), 0) for i in range(n)]
    points = np.array(points + [(0, 0, height), (0, 0, 0)])
    members = [(i, n + i, -1 / (2 * s)) for i in range(n)]
    members += [(i, n + (i + 1) % n, 1 / (2 * s)) for i in range(n)]
    members += [(i, 2 * n, 1) for i in range(n)] + [(n + i, 2 * n + 1, 1) for i in range(n)]
    size = len(points)
    omega = np.zeros((size, size))
    lengths = np.zeros((len(members), 3 * size))
    for row, (i, j, w) in enumerate(members):
        omega[i, i] += w
        omega[j, j] += w
        omega[i, j] -= w
        omega[j, i] -= w
        lengths[row, 3 * i:3 * i + 3] = points[i] - points[j]
        lengths[row, 3 * j:3 * j + 3] = points[j] - points[i]
    if abs(omega @ points).max() > 1e-12:
        raise SystemExit("forces do not balance")
    axes = np.eye(3)
    rigid = [np.tile(e, size) for e in axes] + [np.cross(e, points).ravel() for e in axes]
    S = np.kron(omega, axes)
    motions = null_space(np.vstack([lengths, rigid]))
    nulls = int(np.sum(abs(np.linalg.eigvalsh(S)) < 1e-9))
    common = null_space(np.vstack([lengths, rigid, S]), rcond=1e-9).shape[1]
    least = np.linalg.eigvalsh(motions.T @ S @ motions)[0]
    return motions.shape[1], nulls, common, least


print(" n  height/critical  motions  null vectors of S  of these, motions  least x'Sx")
for n in range(4, 9):
    for factor, sign in ((0.5, -1), (1.0, 0), (1.5, 1)):
        count, nulls, common, least = star(n, factor * critical(n))
        print(f"{n:2d}  {factor:15.1f}  {count:7d}  {nulls:17d}  {common:17d}  {least:+10.5f}")
        good = abs(least) < 1e-9 if sign == 0 else sign * least > 0.01
        if (count, nulls, common) != (2 * n + 1, 12, 0) or not good:
            raise SystemExit("UNEXPECTED")
print("OK: the count is 12 at every height, the least value changes sign at the critical height.")
