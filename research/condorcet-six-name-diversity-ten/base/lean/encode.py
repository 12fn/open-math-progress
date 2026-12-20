"""Prepare kernel inputs from the ranking files, including small projection witnesses."""
from pathlib import Path
from itertools import combinations

base = Path(__file__).resolve().parent
for n,s in [(6,45),(7,42),(8,41),(9,39)]:
    src = (base.parent/'cert'/f'orders{n}.txt').read_text()
    ranks = [[w.index(str(i+1)) for i in range(n)] for w in src.splitlines()]
    data = [sum(a << (4*i) for i,a in enumerate(p)) for p in ranks]
    picks = []
    for S in reversed(list(combinations(range(n),6))):
        reps = {}
        for i,p in enumerate(ranks):
            matrix = tuple(p[a]<p[b] for a in S for b in S)
            reps.setdefault(matrix,i)
        picks.append([reps[k] for k in sorted(reps)[:s]])
    (base/f'Case{n}.lean').write_text(f'''-- Generated using encode.py. Each Boolean check is proved in the kernel.
import Lower
namespace Diversity
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def D{n} : Domain := List.map rankOf {data}
def rows{n} : List (List Nat) := {picks}

theorem valid{n} : validB (List.range {n}) D{n} := by decide +kernel
theorem free{n} : freeB (List.range {n}) D{n} := by decide +kernel
theorem views{n} : allSix {s} D{n} ((List.range {n}).sublistsLen 6) rows{n} := by decide +kernel

theorem witness{n} : Valid (List.range {n}) D{n} ∧ CD (List.range {n}) D{n} ∧
    Abundant (List.range {n}) D{n} {s} :=
  lower valid{n} free{n} views{n}
#print axioms witness{n}
end Diversity
''')
