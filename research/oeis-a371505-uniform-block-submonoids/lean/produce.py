"""Rebuild small Lean proof inputs. Run from lean/ with python3 -B."""
from functools import cache
from pathlib import Path
import sys
sys.path.append('..')
from check import partitions


def graph(k):
    data = Path(f'../cert/{k}.txt').read_text().splitlines()
    n = int(data[0].split()[2])
    down = [set(map(int, l.split()[2:])) for l in data[1:1+n]]
    # A fixed order optimized for sharing, with an initial split at 16.
    pre = [167, 26, 83, 100, 62] if k == 16 else []
    p = pre + [x for x in map(int, Path(f'perm{k}').read_text().split())
               if x not in pre]
    if sorted(p) != list(range(n)):
        raise ValueError('bad permutation')
    rows = [sum(1 << l for l, j in enumerate(p[r+1:])
                if j not in down[i] and i not in down[j])
            for r, i in enumerate(p)]
    return p, rows, len(pre), int(data[-1].split()[1])


def mass(rows, m):
    states = {m: 1}
    work = 0
    for a in rows:
        work += len(states)
        nxt = {}
        for s, w in states.items():
            t = s >> 1
            nxt[t] = nxt.get(t, 0) + w
            if s & 1:
                z = t & a
                nxt[z] = nxt.get(z, 0) + w
        states = nxt
    return work, states[0]


def module(name, imports, lines):
    head = ['import ' + i for i in imports] + [
        '', 'namespace UBP', '', 'set_option maxHeartbeats 500000000',
        'set_option maxRecDepth 5000', 'set_option Elab.async false', '']
    Path(name + '.lean').write_text('\n'.join(head + lines + ['', 'end UBP', '']))


def formal(k):
    perm, rows, split, expected = graph(k)
    body = [f'def g{k}_{split} : List Nat := {rows[split:]}']
    for i in reversed(range(split)):
        body.append(f'def g{k}_{i} := {rows[i]} :: g{k}_{i+1}')
    module(f'Graph{k}', ['Count'], body)
    ts = partitions(k)
    names = [[j for j in ts[i] if j > 1] for i in perm]
    module(f'Names{k}', [f'Graph{k}', 'Shapes'], [
        f'def labels{k} : List Shape := {names}',
        f'theorem perm{k} : labels{k}.Perm (types {k}) := by',
        '  apply List.isPerm_iff.mp', '  decide +kernel',
        f'theorem unique{k} : labels{k}.Nodup := by decide +kernel',
        f'theorem rows{k} : matrix labels{k} = g{k}_0 := by decide +kernel'])
    leaves = []
    join = []
    dec = '(by decide +kernel)'

    @cache
    def branch(i, m):
        label = f'b{k}_{branch.cache_info().misses}'
        if i == split:
            work, total = mass(rows[split:], m)
            leaves.append((work, f'theorem {label} : count g{k}_{i} {m} = {total} := by decide +kernel'))
        else:
            a = rows[i]
            s = m >> 1
            u, y = branch(i+1, s)
            if m & 1:
                t = s & a
                v, z = branch(i+1, t)
                total = y + z
                proof = f'yes g{k}_{i+1} {a} {m} {s} {t} {y} {z}\n    {dec} {dec} {dec} {u} {v}'
            else:
                total = y
                proof = f'no g{k}_{i+1} {a} {m} {s} {y}\n    {dec} {dec} {u}'
            join.append(f'theorem {label} : count g{k}_{i} {m} = {total} :=\n  {proof}')
        return label, total

    m = 2**len(perm) - 1
    root, total = branch(0, m)
    if total != expected:
        raise ValueError('certificate mismatch')
    batches = []
    for work, line in leaves:
        if not batches or batches[-1][0] + work > 740000:
            batches.append([0, []])
        batches[-1][0] += work
        batches[-1][1].append(line)
    imports = ['Lemmas']
    for i, (_, lines) in enumerate(batches):
        name = f'Batch{k}_{i}'
        module(name, [f'Graph{k}'], lines)
        imports.append(name)
    join.append(f'theorem result{k} : (antichains g{k}_0).card = {total} :=\n'
                f'  conclude g{k}_0 {m} {total} {dec} {root}')
    module(f'Order{k}', imports, join)


if __name__ == '__main__':
    for k in (15, 16):
        formal(k)
