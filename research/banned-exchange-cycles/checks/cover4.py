"""n=4: every one of the 2^14 families of banned cycles of length >= 3, except 'none' and 'all', contains a relabelled copy of
the situation required by P1 or P2 (whose failure check_certs.py verifies for every status of the remaining cycles)."""
import itertools
if not __debug__: raise SystemExit('run without -O')      # the checks are asserts
from model import all_cycles
def norm(c): k = c.index(min(c)); return c[k:]+c[:k]
long = [c for c in all_cycles(4) if len(c) > 2]; idx = {c: k for k, c in enumerate(long)}
need = set()
for g in itertools.permutations(range(4)):
    m = lambda c: idx[norm(tuple(g[v] for v in c))]
    need.add((m((0,3,2,1)), m((0,3,1))))   # P1: first banned, second allowed
    need.add((m((1,3,2)), m((0,3,2,1))))   # P2: first banned, second allowed
miss = [F for F in range(1 << len(long)) if not any(F >> b & 1 and not F >> a & 1 for b, a in need)]
print(len(long), "long cycles;", 2**len(long)-len(miss), "families covered; uncovered:", [bin(F).count("1") for F in miss], "banned long cycles")
assert miss == [0, 2**len(long)-1]
