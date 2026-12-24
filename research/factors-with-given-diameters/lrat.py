"""python3 lrat.py file.cnf file.lrat : checks an LRAT proof (text form). Every added clause must follow by unit propagation along the
listed clauses; other proof steps (RAT) are refused. Accepts only if the empty clause is derived."""
import sys
def check(cnf, proof):
    L = open(cnf).read().split('\n'); h = L[0].split(); assert h[:2] == ['p', 'cnf']
    D = {}
    for i, l in enumerate(L[1:int(h[3]) + 1], 1):
        y = list(map(int, l.split())); assert y[-1] == 0 and 0 not in y[:-1]; D[i] = y[:-1]
    assert len(D) == int(h[3]) and not any(L[int(h[3]) + 1:]); steps = 0
    for l in open(proof):
        t = l.split()
        if not t: continue
        if t[1] == 'd':
            for i in t[2:-1]: del D[int(i)]
            continue
        i = int(t[0]); z = t.index('0'); assert i not in D and t[-1] == '0'
        new = list(map(int, t[1:z])); false = set(new)      # the literals that are false under the assumption
        done = False
        for j in map(int, t[z+1:-1]):
            if j < 0: return 'REJECTED: RAT step', i
            free = [y for y in D[j] if y not in false]
            if not free: done = True; break
            if len(set(free)) > 1 or -free[0] in false: return 'REJECTED: not a unit clause', i
            false.add(-free[0])
        if not done: return 'REJECTED: no contradiction', i
        steps += 1
        if not new: return 'PROOF OK', steps
        D[i] = new
    return 'REJECTED: no empty clause', steps
if __name__ == '__main__':
    r = check(*sys.argv[1:3]); print(*r); sys.exit(r[0] != 'PROOF OK')
