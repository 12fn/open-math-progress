"""Translate positive records to Lean and compute auxiliary proof witnesses."""
from fractions import Fraction
from math import lcm
from collections import deque


def graph(code):
    n = ord(code[0]) - 63
    L = [[] for _ in range(n)]
    s = ''.join(format(ord(c)-63, '06b') for c in code[1:])
    k = 0
    for j in range(n):
        for i in range(j):
            if s[k] == '1':
                L[i].append(j)
                L[j].append(i)
            k += 1
    return L


def inverse(L):
    n = len(L)
    rows = [[Fraction(j in nb or i == j == n-1) for j in range(n)]
            + [Fraction(i == j) for j in range(n)] for i, nb in enumerate(L)]
    for j in range(n):
        r = next(i for i in range(j, n) if rows[i][j])
        rows[r], rows[j] = rows[j], rows[r]
        rows[j] = [a/rows[j][j] for a in rows[j]]
        for i in range(n):
            if i != j and rows[i][j]:
                rows[i] = [a - rows[i][j]*b for a, b in zip(rows[i], rows[j])]
    d = lcm(*(a.denominator for row in rows for a in row[n:]))
    return d, [int(d*a) for row in rows for a in row[n:]]


def potentials(L, s):
    D, cycle = [], None
    n = len(L)
    for u in range(n):
        for v in range(n):
            if v not in L[u]:
                D.extend([0]*n)
                continue
            Q = deque([[v]])
            dist = [s]*n
            dist[v] = 0
            while Q:
                path = Q.popleft()
                w = path[-1]
                if len(path) == s-1 and w in L[u]:
                    cycle = [u] + path
                for a in L[w]:
                    if a != u and dist[a] > len(path):
                        dist[a] = len(path)
                        Q.append(path+[a])
            D.extend(dist)
    assert cycle is not None
    return D, cycle


def pack(data, bits):
    assert all(0 <= a < 1 << bits for a in data)
    return hex(sum(a << (bits*i) for i, a in enumerate(data)))


def emit(line, idx):
    code, girth, _, _, *vector = line.split()
    s = int(girth)
    L = graph(code)
    n = len(L)
    d, R = inverse(L)
    D, C = potentials(L, s)
    print(f'-- {code}')
    print(f'def g{idx} : Rows {n} := fun i => {L}.getD i.val []')
    print(f'def x{idx} : Fin {n} → ℤ := fun i => ({list(map(int,vector))} : List ℤ).getD i.val 0')
    print(f'def r{idx} : Fin {n} → Fin {n} → ℤ := fun i j =>')
    print(f'  Int.ofNat (({pack([a+32768 for a in R],16)} >>> (16*({n}*i.val+j.val))) % 65536) - 32768')
    print(f'def d{idx} : Fin {n} → Fin {n} → Fin {n} → ℕ := fun i j k =>')
    print(f'  ({pack(D,4)} >>> (4*({n}*({n}*i.val+j.val)+k.val))) % 16')
    print(f'def c{idx} : Fin {s} → Fin {n} := fun i => {C}.getD i.val 0')
    print(f'theorem ok{idx} : Good {s} g{idx} := by')
    print(f'  apply certified (x := x{idx}) (r := {n-1}) (d := {d}) (R := r{idx}) (D := d{idx}) (c := c{idx})')
    print('  all_goals decide +kernel')
    return n,s


def main():
    print('import Nuts\nopen Nuts\nset_option maxHeartbeats 2000000')
    print('set_option maxRecDepth 8192')
    groups = {}
    for idx, line in enumerate(open('positives.txt')):
        groups.setdefault(emit(line,idx),[]).append(idx)
    for (n,s), ids in groups.items():
        name = f'atLeast_{n}_{s}'
        graphs = ', '.join('g'+str(i) for i in ids)
        print(f'theorem {name} : AtLeast {n} {s} {len(ids)} := by')
        print(f'  apply lower (L := [{graphs}])')
        print('  · rfl')
        print('  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, '
              'forall_const, and_true, '+', '.join('ok'+str(i) for i in ids)+']')
        print('  · decide +kernel')
        print(f'#print axioms {name}')

    for n in [21, 23, 24]:
        a = len(groups[n, 8])
        b = len(groups[n, 9])
        print(f'theorem cumulative_{n} : Threshold {n} 8 {a+b} ∧ Threshold {n} 9 {b} :=')
        print(f'  cumulative (by decide +kernel) atLeast_{n}_8 atLeast_{n}_9')
        print(f'#print axioms cumulative_{n}')


if __name__ == '__main__':
    main()
