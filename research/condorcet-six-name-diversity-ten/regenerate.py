"""Reproduce the small text certificates from the sorted enumeration in work/."""
from pathlib import Path
from classify import SIXES, admitted, census, rules

def small(full):
    views = [[w.translate(str.maketrans('', '', ''.join(x for x in w if x not in S)))
              for S in SIXES] for w in full]
    covered = [set() for _ in SIXES]
    needed = set(range(len(SIXES)))
    chosen = []
    left = list(range(len(full)))
    while needed:
        def gain(i):
            return sum(views[i][k] not in covered[k] for k in needed)
        i = max(left,key=gain)
        left.remove(i)
        chosen.append(i)
        for k in list(needed):
            covered[k].add(views[i][k])
            if len(covered[k])>=39:
                needed.remove(k)
    for i in chosen[:]:
        rest = [j for j in chosen if i!=j]
        if all(len({views[j][k] for j in rest})>=39 for k in range(len(SIXES))):
            chosen.remove(i)
    return [full[i] for i in chosen]

work = Path('work')
for word in (work/'systems.txt').read_text().splitlines():
    full = admitted(rules(word))
    if min(census(full))>=39:
        (work/'rules.txt').write_text(word+'\n')
        (work/'orders.txt').write_text(''.join(w+'\n' for w in full))
        (work/'core.txt').write_text(''.join(w+'\n' for w in small(full)))
        break
else:
    raise ValueError('no witness')
