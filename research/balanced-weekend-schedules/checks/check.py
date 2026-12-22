"""Independent validator for signed opponent matrices. No search or construction."""
from pathlib import Path
import sys

def require(test, message):
    if not test:
        raise ValueError(message)

def check(rows, n):
    m = n - 1
    require(n >= 8 and not n % 2, "league size")
    require(len(rows) == n and all(len(row) == 2*m for row in rows), "dimensions")
    home = {}
    for i, row in enumerate(rows, 1):
        others = set(range(1, n+1)) - {i}
        for half in (row[:m], row[m:]):
            require(set(map(abs, half)) == others, f"half for team {i}")
        for t, v in enumerate(row):
            j = abs(v)
            require(rows[j-1][t] == (-i if v > 0 else i), f"reciprocity {i} slot {t+1}")
            if v > 0:
                require((i,j) not in home, "duplicate venue")
                home[i,j] = t+1
            if t:
                require(abs(row[t-1]) != j, "repeat")
            if t % 2:
                require(row[t-1]*v < 0, f"weekend {i} slot {t+1}")
    require(len(home) == n*m, "venue coverage")
    norm = sum(abs(abs(home[i,j] - home[j,i]) - m) for i,j in home if i < j)
    require(4*norm >= n*(n-2), "lower bound")
    return norm

# The last four entries are supplementary examples, not induction seeds.
expected = {8:32, 10:164, 12:248, 128:4864, 130:5376, 256:18176, 258:19456}

def parse(text):
    return [list(map(int,line.split())) for line in text.splitlines()]

def certificate(n):
    import gzip
    name = Path(__file__).with_name('certificates') / f'S{n}.txt'
    return name.read_text() if n <= 12 else gzip.decompress(name.with_suffix('.txt.gz').read_bytes()).decode()

def verify(rows, n, claim):
    norm = check(rows, n)
    require(norm == claim, "wrong norm")
    require(norm >= (n//2)**2 - 1, "refined lower bound")
    if n <= 12:
        require(4*norm < 7*n*n, "upper bound base")

if __name__ == "__main__":
    if len(sys.argv) > 1:
        for name in sys.argv[1:]:
            data = parse(Path(name).read_text())
            print(name, check(data, len(data)))
    else:
        for size, claim in expected.items():
            verify(parse(certificate(size)), size, claim)
            print(f"n={size}, norm={claim} OK")
