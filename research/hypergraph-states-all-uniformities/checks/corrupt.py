"""Each isolated mutation of a verified input block must be rejected."""
from verify import read, check_block

blocks = dict(read("checks/table.csv"))
for k in [2, 3, 4, 6]:
    check_block((k, blocks[k]))

tests = [
    (2, 1, 7, "1"),   # fake correction on a plateau
    (3, 2, 3, "0 2"), # missed centers
    (3, 6, 4, "0"),   # reversed winning endpoint
    (3, 0, 5, ""),    # missed exact zero slopes
    (4, 1, 8, "0"),   # wrong power in same-base tie
    (4, 0, 6, "1/2"), # wrong limiting square
    (6, 0, 7, "1"),   # wrong direction of convergence
    (6, 1, 9, "0 1/2"), # wrong decay base
    (6, 1, 10, "1"),  # wrong squared correction coefficient
    (6, 0, 2, "2"),   # duplicate residue
]
for k, n, column, bad in tests:
    rows = [row[:] for row in blocks[k]]
    if rows[n][column] == bad:
        raise ValueError("ineffective mutation", k, n, column)
    rows[n][column] = bad
    try:
        check_block((k, rows))
    except ValueError:
        continue
    raise ValueError("accepted a corrupted block", k, n, column)
print(f"Rejected all {len(tests)} mutations")
