#!/usr/bin/env python3
"""Standalone expansion and destination-label replay of the lists in proof.md."""
from pathlib import Path

ROOT = Path(__file__).resolve().parent

def waves(n, paper):
    begin = f"~~~waves{n}\n"
    if paper.count(begin) != 1:
        raise ValueError("missing or repeated wave block")
    block, end, _ = paper.split(begin)[1].partition("\n~~~")
    if not end:
        raise ValueError("missing end of wave block")
    return block.split()

def replay(n, tokens):
    board = [(j,j) for j in range(n,0,-1)]
    boundaries = []
    for token in tokens:
        u, v = map(int, token.split("→"))
        if u == v or not (1 <= u <= n and 1 <= v <= n):
            raise ValueError(f"bad wave {token}")
        while u != v:
            t = u + (1 if u < v else -1)
            i = min(u,t)
            (a,b), (c,d) = board[i-1:i+1]
            if c >= b:
                raise ValueError(f"nonforward exchange in {token}")
            board[i-1] = tuple(sorted((a,c)))
            board[i] = tuple(sorted((b,d)))
            boundaries.append(i)
            u = t
    if board != [(j,j) for j in range(1,n+1)]:
        raise ValueError("wrong destination board")
    if 3*len(boundaries) != n*(2*n-1):
        raise ValueError("wrong length")
    return boundaries

if __name__ == "__main__":
    paper = (ROOT / 'proof.md').read_text(encoding='utf8')
    for n in (24,26):
        tokens = waves(n, paper)
        expected = list(map(int, (ROOT / f'certs/{n}.txt').read_text().split()))
        moves = replay(n, tokens)
        if [n] + moves != expected:
            raise ValueError("printed waves and certificate disagree")
        print(f"OK n={n}, {len(tokens)} waves encode exactly {len(moves)} certified moves")
        u,v = map(int, tokens[-1].split("→"))
        changed = tokens[:-1] + [f"{v}→{u}"]
        if abs(u-v) <= 1:
            raise ValueError("choose a longer wave to mutate")
        try:
            replay(n,changed)
        except ValueError as exc:
            print(f"n={n} reversed final wave rejected ({exc})")
        else:
            raise RuntimeError("wave mutation accepted")
