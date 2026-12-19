"""Proof search by incremental subset sums and backward dependency analysis."""
import json
from pathlib import Path


def prove(l, k):
    n = k*k + (l*(l-1)//2+1)*k + l*(l-2)

    def solve(c):
        log = []
        # For each colour, table[r,u][y] stores one representation of y
        # with r different values and u copies beyond the first of each.
        seen = [{(0, 0): {0: ()}}, {(0, 0): {0: ()}}]
        todo = list(c)
        for x in todo:  # new forced assignments are appended as we go
            b = c[x]
            table = seen[b]
            for r, u in sorted(table, reverse=True):
                if r >= l:
                    continue
                for w in range(k-l-u+1):
                    if r+1 == l and u+w < k-l:
                        continue
                    z = x*(w+1)
                    if z > n:
                        break
                    out = table.setdefault((r+1, u+w), {})
                    for y, vs in table[r, u].items():
                        t = y+z
                        if t > n or t in out:
                            continue
                        xs = vs+(x,)*(w+1)
                        out[t] = xs
                        if r+1 != l:
                            continue
                        if t in c:
                            if c[t] == b:
                                return trim([b, *xs], set(xs) | {t}, log)
                        else:
                            c[t] = 1-b
                            todo.append(t)
                            log.append((b, t, xs))

        # A branch that never uses its assumption proves the parent directly.
        z = next(i for i in range(1, n+1) if i not in c)
        a, p = solve({**c, z: 0})
        if z not in p:
            return trim(a, p, log)
        d, q = solve({**c, z: 1})
        if z not in q:
            return trim(d, q, log)
        return trim([2, z, a, d], (p | q)-{z}, log)

    def trim(tree, need, log):
        # Keep only forced assignments used by the contradiction.
        for b, t, xs in reversed(log):
            if t in need:
                need.remove(t)
                need.update(xs)
                tree = [b, *xs, tree]
        return tree, need

    tree, need = solve({1: 0})
    assert need == {1}
    return tree


if __name__ == '__main__':
    Path('cert').mkdir(exist_ok=True)
    for l in range(3, 7):
        for k in range(l+(l >= 5), l+4):
            s = json.dumps(prove(l, k), separators=(',', ':'))
            Path(f'cert/{l}-{k}.json').write_text(s+'\n')
            print(l, k, s.count('['), s.count('[2,'), flush=True)
