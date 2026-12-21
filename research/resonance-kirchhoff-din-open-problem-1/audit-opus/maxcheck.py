"""Numerics for maximum.md: (a) among starphenes of fixed h, balanced is the unique max (h<=40);
(b) K(balanced)/h^5 -> 32/243."""
import importlib.util
spec = importlib.util.spec_from_file_location('sf', '../formula.py')
sf = importlib.util.module_from_spec(spec); spec.loader.exec_module(sf)
for h in range(4, 41):
    best = sorted(((sf.star(a, b, h - 1 - a - b)[1], (a, b, h - 1 - a - b))
                   for a in range(h) for b in range(h - a)), reverse=True)
    top = best[0][1]
    assert max(top) - min(top) <= 1, (h, top)
    # all maximizers are permutations of the same multiset
    assert all(sorted(t) == sorted(top) for K, t in best if K == best[0][0])
    assert any(sorted(t) != sorted(top) and K < best[0][0] for K, t in best) or h < 5
print('(a) balanced starphene is the unique max among starphenes for 4<=h<=40')
for a in (10, 30, 100, 300, 1000):
    h = 3 * a + 1
    K = sf.star(a, a, a)[1]
    r = float(K) / h ** 5
    print(f'(b) a={a} h={h}: K/h^5 = {r:.6f}  (32/243 = {32/243:.6f}); (K-32h^5/243)/h^4 = {(float(K)-32*h**5/243)/h**4:.4f}')
