"""Checks the schedules for small sizes from extension.md. No search. Uses the validator of check.py."""
from pathlib import Path
from check import check, parse

def worst(rows):
    m = len(rows) - 1
    date = {(i, abs(v), t >= m): t % m for i, row in enumerate(rows, 1) for t, v in enumerate(row)}
    return max(abs(date[i, j, False] - date[i, j, True]) for i, j, half in date if not half)

folder = Path(__file__).with_name('certificates')
for name, total in (('S8_D20', 20), ('S10_D36', 36)):
    rows = parse((folder / f'{name}.txt').read_text())
    if check(rows, len(rows)) != total:
        raise ValueError(name)
    print(f"{name}: valid, total deviation {total}, largest single deviation {worst(rows)}")
for path in sorted(folder.glob('S*_cap2.txt'), key=lambda p: (len(p.name), p.name)):
    rows = parse(path.read_text())
    total = check(rows, len(rows))
    if worst(rows) != 2:
        raise ValueError(path.name)
    print(f"{path.stem}: valid, total deviation {total}, largest single deviation 2")
