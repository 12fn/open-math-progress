"""Certificate for n = 7, step 1: which clauses must a family obey if RI-worst never fails? Writes them to a file.
(a) witnesses7.json: each witness (x, y, P, i) is checked from the definitions by witness_clause of checks/check_usable.py.
(b) lemmas7.json: "if the cycles in `legal` are legal, one of those in `banned` is legal". Each lemma lists pairs of markets (before,
    after). market() checks from the definitions that RI-worst fails for the owner, whatever the status of the cycles not mentioned.
    refuted() then checks by exhaustive case splitting that these clauses imply the lemma.
Usage: python3 make7.py [output file]      (default: clauses7.txt next to this program)"""
import sys, json, os
if not __debug__: raise SystemExit('run without -O')      # the checks are asserts
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H, '..', 'checks'))
from check_usable import witness_clause
from model import allocations, blocked, is_improvement, rank

def market(m):
    b = m['before']; a = [list(l) for l in b]; a[m['agent']] = m['after']; i = m['owner']
    L = {tuple(c) for c in m['legal']}; N = {tuple(c) for c in m['banned']}
    assert not L & N and is_improvement(b, a, i)
    must = lambda c: c in L          # legal for certain
    may = lambda c: c not in N       # possibly legal
    worst = max(rank(a, i, z[i]) for z in allocations(a, must) if not blocked(a, may, z))   # in the core after, for certain
    assert any(not blocked(b, may, z) for z in allocations(b, must))                        # the core before is not empty
    for z in allocations(b, may):                                                           # before, the owner always gets more
        if rank(b, i, z[i]) >= worst: assert blocked(b, must, z)
    return {(c, False) for c in L} | {(c, True) for c in N}

def refuted(cl, val):
    val = dict(val)
    while True:
        unit = None; short = None
        for c in cl:
            if any(val.get(v) == s for v, s in c): continue
            r = [(v, s) for v, s in c if v not in val]
            if not r: return True
            if len(r) == 1: unit = r[0]; break
            if short is None or len(r) < len(short): short = r
        if unit: val[unit[0]] = unit[1]; continue
        if short is None: return False
        v, s = short[0]; return refuted(cl, {**val, v: s}) and refuted(cl, {**val, v: not s})

if __name__ == "__main__":
    s = lambda c: ''.join(map(str, c)); out = set(); line = lambda A, B: ' '.join(['-'+s(c) for c in sorted(A)]+['+'+s(c) for c in sorted(B)])
    W = json.load(open(os.path.join(H, 'witnesses7.json')))
    for w in W:
        n = len(w[0]); assert len(w[1]) == n and sorted(w[0]) == sorted(w[1]) == list(range(n))
        out.add(line(*witness_clause(n, w)))
    K = json.load(open(os.path.join(H, 'lemmas7.json'))); nm = 0
    for l in K:
        cl = [market(m) for m in l['markets']]; nm += len(cl); A = [tuple(c) for c in l['legal']]; B = [tuple(c) for c in l['banned']]
        assert all(len(m['before']) == l['n'] for m in l['markets'])
        assert not set(A) & set(B) and refuted(cl, {**{c: True for c in A}, **{c: False for c in B}})
        out.add(line(A, B))
    open(sys.argv[1] if len(sys.argv) > 1 else os.path.join(H, 'clauses7.txt'), 'w').write('\n'.join(sorted(out)) + '\n')
    assert (len(W), len(K), nm, len(out)) == (1310, 725, 2687, 2034)
    print(len(W), 'witnesses and', len(K), 'lemmas with', nm, 'markets checked,', len(out), 'clauses')
