"""Restrict the search instance read from stdin to its first r values."""
import sys
r = int(sys.argv[1])
n, m = map(int, input().split())
assert 1 <= r <= n
v = input().split()[:r]
edges = [list(map(int, input().split())) for _ in range(m)]
edges = [e for e in edges if e[-1] < r]  # sorted endpoints
print(r, len(edges))
print(*v)
for e in edges:
    print(*e)
