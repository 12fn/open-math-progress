"""Verify the endpoint estimate in Sections 10 and 16 of proof.md, with check_chains."""
from functools import cache
from math import gcd
from pathlib import Path
import subprocess
import sys

from check_four import incompatible, need


@cache
def orbit(mu, h, b):
    """All d for which (28-5b)*2^mu*16^t = d modulo 5h, indexed by d."""
    m = 5*h
    x = (28-5*b) * 2**mu % m
    indices = {}
    while x not in indices:
        indices[x] = len(indices)
        x = x*16 % m
    need(indices[x] == 0, "non-periodic orbit")
    return m, indices


def families(exe, file):
    rows = [tuple(map(int, line.split())) for line in Path(file).read_text().splitlines()]
    commands = []
    for a, p, d in rows:
        if p:
            commands.append(f'55999 56000 {a} {p} {d}\n')
        else:
            need(3 <= a <= 255 and a % 2 and d == 0, 'invalid factor')
    output = subprocess.check_output([exe, '--band'], input=''.join(commands), text=True)
    need(len(output.splitlines()) == len(commands), 'missing family result')
    results = iter(output.splitlines())
    for a, p, d in rows:
        if not p:
            yield False, [(a, 0)]
        else:
            r = list(map(int, next(results).split()))
            need(len(r) == 2*r[0]+1, 'malformed exclusion list')
            yield True, [(h, b) for h, b in zip(r[1::2], r[2::2]) if gcd(h, b) == 1]


def failure_conditions(tests, d):
    for family, tests_for_row in tests:
        options = set()
        for m, idx in tests_for_row:
            i = idx.get(d % m)
            if i is not None:
                options.add((len(idx), i))
        if not family:
            if not options:
                continue
            p, r = options.pop()
            options = {(p, i) for i in range(p) if i != r}
        if not options:
            yield []
            return
        if (1, 0) not in options:
            yield sorted(options)


def verify(exe, file):
    rows = list(families(exe, file))
    tests = [[(flag, [orbit(mu, h, b) for h, b in row]) for flag, row in rows]
             for mu in range(4)]
    count = 0
    for d in range(1, 327680, 2):
        if d % 5 == 0:
            continue
        mu, = (i for i in range(4) if (28*2**i-d) % 5 == 0)
        clauses = list(failure_conditions(tests[mu], d))
        need(incompatible(clauses), f'uncovered endpoint offset {d}')
        count += 1
    print(f'Verified {count} endpoint offsets using {len(rows)} rows')


def verify_wide(exe, file, offsets, extra):
    rows = list(families(exe, file)) + list(families(exe, extra))
    lines = [str(int(flag)) + ''.join(f' {h} {b}' for h, b in row) + '\n'
             for flag, row in rows]
    subprocess.run([offsets], input=''.join(lines), text=True, check=True)


if __name__ == '__main__':
    try:
        if len(sys.argv) == 5:
            verify_wide(*sys.argv[1:])
        else:
            need(len(sys.argv) == 3, 'invalid arguments')
            verify(sys.argv[1], sys.argv[2])
    except (ValueError, IndexError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(f'Rejected endpoint certificate: {error}')
