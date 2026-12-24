"""How a table of 30 rows for GP(3k,k) can be found. Only the outer three labels of a column matter for the next
column. So go through the 30 phases, keep all outer triples that can be reached, and close up at phase 30.
The result has the same form as ../columns.txt but need not be the table of the paper."""
from itertools import permutations
from math import gcd

def columns(t, last=False):
    """Digit strings for column t: outer triple -> one completion. Fixed parity pattern in each kind of column."""
    even = (1, 0, 1) if last else (1, 0, 0) if t % 2 else (0, 1, 1)
    digits, out = range(1, 8+last), {}
    for d in permutations(digits, 6):
        x, y = [7*t+c for c in d[:3]], [7*t+c for c in d[3:]]
        if tuple(c % 2 for c in x) != even: continue
        if (last or t % 2 == 0) and x[1] % 3 == 0: continue     # a last column meets the label 3 of column 0
        if all(gcd(x[i], y[i]) == gcd(y[i], y[i-1]) == 1 for i in range(3)): out.setdefault(tuple(x), d)
    return out

def follows(a, b): return all(gcd(p, q) == 1 and q-p <= 10 for p, q in zip(a, b))

reach = [{(2, 1, 3): None}]
for t in range(1, 31):
    if t % 2:                                                   # the stack may also end here
        ends = columns(t, True)
        reach[-1] = {x: p for x, p in reach[-1].items() if any(follows(x, y) for y in ends)}
    reach.append({y: x for y in columns(t) for x in reach[-1] if follows(x, y)})
x, path = (212, 211, 213), []
for t in range(30, 0, -1):
    x = reach[t][x]
    path.append(x)
path.reverse()
word = lambda d: ''.join(map(str, d))
for t, x in enumerate(path):
    end = [word(next(d for y, d in columns(t, True).items() if follows(path[t-1], y)))] if t % 2 else []
    print(word(columns(t)[x]), *end)
