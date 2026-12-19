#!/usr/bin/env python3
"""Exercise check.py on intact certificates and four types of corruption."""
from pathlib import Path
from check import verify

for n in (24, 26):
    data = (Path(__file__).parent / 'certs' / f'{n}.txt').read_text()
    verify(n, data)
    tokens = data.split()
    if tokens[-1] == '1':
        raise RuntimeError("the substitution must change the witness")
    tests = [
        ("substitution", tokens[:-1] + ['1'], "wrong final board"),
        ("invalid boundary", tokens[:1] + [str(n)] + tokens[2:], "invalid boundary"),
        ("truncation", tokens[:-1], "length"),
        ("wrong header", [str(n-1)] + tokens[1:], "number of piles"),
    ]
    for name, candidate, expected in tests:
        try:
            verify(n, ' '.join(candidate))
        except ValueError as exc:
            if expected not in str(exc):
                raise
            print(f"n={n} {name} rejected ({exc})")
        else:
            raise RuntimeError(f"accepted {name} for n={n}")
