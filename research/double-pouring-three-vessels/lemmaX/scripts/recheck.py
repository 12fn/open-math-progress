#!/usr/bin/env python3
"""recheck.py FILE [K]: independent (pure Python, breadth-first, no shared code) re-check of every K-th witness line 'n M=.. a=.. P=..' in a mina output file."""
import sys, re
K = int(sys.argv[2]) if len(sys.argv) > 2 else 1
ok = bad = 0
for i, line in enumerate(open(sys.argv[1])):
    if i % K: continue
    m = re.match(r"(\d+) M=(\d+) .* a=(\d+) P=(\d+)", line)
    if not m: continue
    n, M, a, P = map(int, m.groups())
    assert 5 * 2**M < n <= 10 * 2**M
    level = {tuple(sorted((a, P, n - a - P)))}
    good = True
    for step in range(M + 1):
        for s in level:
            if s[0] <= 0 or s[0] == s[1] or s[1] == s[2]: good = False; break
        if not good or step == M: break
        nxt = set()
        for (x, y, z) in level:
            nxt.add(tuple(sorted((2 * x, y - x, z)))); nxt.add(tuple(sorted((2 * x, y, z - x)))); nxt.add(tuple(sorted((x, 2 * y, z - y))))
        level = nxt
    if good: ok += 1
    else: bad += 1; print("BAD", line.strip())
print("%s: rechecked %d witnesses, %d confirmed M-safe, %d failed" % (sys.argv[1], ok + bad, ok, bad))
