"""Independent literal evaluation of Definition 1, equations (1) and (2)."""
import pathlib
import sys


def require(condition, msg):
    if not condition:
        raise ValueError(msg)


def check(root):
    for v in [*range(163, 168), *range(173, 180)]:
        k, s = (7, 6) if v < 170 else (6, 9)
        lines = (root / f'{v}.txt').read_text().splitlines()
        require(len(lines) == s, f'{v}: size')
        code = []
        for line in lines:
            entries = list(map(int, line.split()))
            W = set(entries)
            require(len(W) == len(entries) == k and min(W) >= 0 and max(W) < v,
                    f'{v}: invalid word')
            code.append(W)
        for i, X in enumerate(code):
            for j, Y in enumerate(code):
                for t in range(int(i == j), v):
                    shifted = {(y+t) % v for y in Y}
                    require(len(X & shifted) <= (2 if i == j else 1),
                            f'{v}: correlation at {i}, {j}, {t}')
        print(f'{v} weight {k}: size >= {s}')


if __name__ == '__main__':
    check(pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else 'cert'))
