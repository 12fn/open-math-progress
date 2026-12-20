"""Referee lower-bound check (audit-opus). Independent of check_lower.py / witness.py.
For each cert/orders{n}.txt: parse rankings (best first), check they are distinct permutations of 1..n,
check the Condorcet property two ways (Sen never-condition on every triple; and brute-force majority
over all 3-voter profiles with repetition on every triple, which suffices since any majority cycle on a
triple is witnessed by 3 voters), then compute |D|_S| for every 6-subset S directly as a set of
restricted strings, and report min and histogram."""
import sys
from itertools import combinations, combinations_with_replacement
from collections import Counter
from pathlib import Path

def restrict(w, S):
    return ''.join(c for c in w if c in S)

def never_ok(local, T):
    # exists x in T and position p with x never in position p
    return any(all(word[p] != x for word in local) for x in T for p in range(3))

def majority_cycle(local):
    words = sorted(local)
    for prof in combinations_with_replacement(words, 3):
        a, b, c = sorted(prof[0])
        def beats(x, y):
            return sum(w.index(x) < w.index(y) for w in prof) >= 2
        if (beats(a, b) and beats(b, c) and beats(c, a)) or (beats(b, a) and beats(c, b) and beats(a, c)):
            return True
    return False

def main(d, k=6):
    for f in sorted(Path(d).glob('orders*.txt')):
        D = [l.strip() for l in f.read_text().split('\n') if l.strip()]
        n = len(D[0]); labels = ''.join(str(i) for i in range(1, n + 1))
        assert all(sorted(w) == sorted(labels) and len(w) == n for w in D), 'bad perm'
        assert len(set(D)) == len(D), 'duplicate'
        for T in combinations(labels, 3):
            local = {restrict(w, T) for w in D}
            assert never_ok(local, T), f'never-condition fails on {T}'
            assert not majority_cycle(local), f'majority cycle on {T}'
        h = Counter(len({restrict(w, S) for w in D}) for S in combinations(labels, k))
        print(f'{f.name}: n={n} |D|={len(D)} Condorcet=OK min_{k}={min(h)} hist={dict(sorted(h.items()))}')

if __name__ == '__main__':
    main(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 6)
