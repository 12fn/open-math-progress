"""Verify each supplied witness by traversing the exact three-way search tree."""
from pathlib import Path
import sys


def safe(a, b, c, remaining):
    if a == b or a == c or b == c or min(a, b, c) <= 0:
        return False
    if remaining == 0:
        return True
    for x, y, z in ((a, b, c), (a, c, b), (b, c, a)):
        if not safe(2 * min(x, y), abs(x - y), z, remaining - 1):
            return False
    return True


def residuals():
    for m in range(3, 12):
        u = 2**m
        for n in range(5 * u + 2, (28 * u - 1) // 5 + 1, 2):
            for k in range(2, m, 4):
                r = n - 2**(m - k)
                if r < 6 * u and r % 2**(k + 1) == 0:
                    yield m, n
                    break


def verify(path):
    rows = path.read_text().splitlines()
    cases = list(residuals())
    if len(rows) != len(cases):
        raise ValueError("row count")
    for line, (m, n) in zip(rows, cases):
        total, a, b = map(int, line.split())
        if total != n or not safe(a, b, n - a - b, m):
            raise ValueError(f"failed at n = {n}")
    # Theorem 7 concerns the entire band. Check the complement of the
    # residual list there separately, without changing the certificate.
    missing = {(m, n) for m in range(3, 12)
               for n in range(5 * 2**m + 1, (28 * 2**m - 1) // 5 + 1)
               if n % 16 == 8} - set(cases)
    if missing != {(4, 88)} or not safe(1, 35, 88 - 1 - 35, 4):
        raise ValueError("Theorem 7 nonresidual case")
    print(f"Verified {len(cases)} small residual sums and (M,n) = (4,88)")


if __name__ == "__main__":
    try:
        verify(Path(sys.argv[1]))
    except (ValueError, IndexError, OSError) as error:
        sys.exit(f"Rejected small certificate: {error}")
