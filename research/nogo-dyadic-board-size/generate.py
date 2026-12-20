"""Regenerate the literal positions and a comparison certificate for the first fold."""
from functools import cache
from pathlib import Path
import json
from construct import build
from check import graph

EXPONENTS = [0, 1, 2, 4, 5, 10, 35, 128, 1024]


def comparison(rows, e):
    # Use the conflict graph only to FIND the certificate. replay.py
    # uses no graph, and computes all responses on the square.
    colors, edges, _ = graph(rows)
    holes = [i for i,c in enumerate("".join(rows)) if c == "."]
    index = {p:i for i,p in enumerate(holes)}
    actions = {index[p]: (colors[p], sum(1 << index[q] for q in edges[p] | {p}))
               for p in sorted(edges)}

    def choices(x,o,k,player):
        # k = -1 represents 0, k>=0 represents 1/2^k.
        if player == 'X' and k > 0:
            yield -1, (x,o,k-1,'O')
        if player == 'O' and k >= 0:
            yield -1, (x,o,-1,'X')
        for i,(c,blocked) in actions.items():
            if c == player and not (blocked & (x|o)):
                if player == 'X':
                    yield i, (x | (1 << i),o,k,'O')
                else:
                    yield i, (x,o | (1 << i),k,'X')

    @cache
    def wins(s):
        return any(not wins(t) for _,t in choices(*s))

    cert = {}

    def visit(s):
        if s in cert:
            return
        response = None
        for move,t in choices(*s):
            if not wins(t):
                visit(t)
                response = move
                break
            if not wins(s):
                visit(t)
        cert[s] = [*s, response]

    for c in 'XO':
        s = (0,0,e,c)
        if wins(s):
            raise ValueError("failed comparison")
        visit(s)
    return list(cert.values())


if __name__ == '__main__':
    for e in EXPONENTS:
        rows = build(e)
        Path(f'cert/e{e}.json').write_text(json.dumps(rows,indent=1)+'\n')
    cert = comparison(build(5),5)
    data = '[\n' + ',\n'.join(json.dumps(a,separators=(',',':')) for a in cert) + '\n]\n'
    print('e=5',len(cert),'entries,',len(data),'bytes')
    if len(data) >= 5_000_000:
        raise ValueError("certificate too large")
    Path('cert/strategy.json').write_text(data)
