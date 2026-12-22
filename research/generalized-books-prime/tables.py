"""Print CERTIFICATES.md from the files rows8 to rows16.

For a line x_1 ... x_m and a prime p <= m, mark x_i mod p when p divides i,
or when i < m and p divides x_i - x_{i+1}. In row r the line fails exactly
when -m*r mod p is marked for some p."""
from math import gcd, prod

print('''# The certificates for the widths 8 to 16

This file is printed by [tables.py](tables.py) from the files `rows8` to `rows16`.

**How to read it.** Row r of the book (r = 1, 2, …) gets the labels mr + 1, …, mr + m. A line x₁ x₂ … x_m says: put the label mr + xᵢ at column i, next to the centre i. For each prime p up to m the table shows the marked residues. The line may be used in row r when, for every p, the remainder of −mr modulo p is **not** marked. In each row take the first line that may be used. The last column says for how many of the rows 1, …, L this is the line in question, where L is the period. For the primes that divide m the remainder of −mr is always 0, and 0 is never marked.
''')
total = 0
for m in range(8, 17):
    primes = [p for p in range(2, m+1) if all(p % d for d in range(2, p))]
    L = prod(p for p in primes if m % p)
    lines = [tuple(map(int, s.split())) for s in open('rows%d' % m)]
    marks = []
    for x in lines:
        assert sorted(x) == list(range(1, m+1))
        marks.append({p: {x[i-1] % p for i in range(1, m+1)
                          if i % p == 0 or (i < m and (x[i-1]-x[i]) % p == 0)} for p in primes})
        assert all(0 not in marks[-1][p] for p in primes if m % p == 0)
    used = [0]*len(lines)
    for r in range(1, L+1):
        k = next(k for k, M in enumerate(marks) if all(-m*r % p not in M[p] for p in primes))
        used[k] += 1
        y = [m*r+t for t in lines[k]]          # and the direct meaning
        assert all(gcd(i, t) == 1 for i, t in enumerate(y, 1))
        assert all(gcd(s, t) == 1 for s, t in zip(y, y[1:]))
    assert sum(used) == L
    total += L
    print('## Width %d: %d lines, period L = %d\n' % (m, len(lines), L))
    print('| Line | Order | ' + ' | '.join('mod %d' % p for p in primes) + ' | Rows |')
    print('|---:|---|' + '---|'*len(primes) + '---:|')
    for k, (x, M) in enumerate(zip(lines, marks), 1):
        cells = [' '.join(map(str, sorted(M[p]))) or '–' for p in primes]
        print('| %d | %s | %s | %d |' % (k, ' '.join(map(str, x)), ' | '.join(cells), used[k-1]))
    print()
print('Together these are %d row classes. Each of them has a line.' % total)
