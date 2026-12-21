"""Generate a self-contained Lean check of the seven normalized color files."""
from pathlib import Path
import json,sys
sys.path.insert(0,'.')
from boundary import boundary

def make(tag,case):
    R=json.loads(Path('cert/'+tag+'_'+case+'.json').read_text())
    D,m=R['base']
    n=len(D)
    if tag=='nine':
        o=[4*x-1201*((x+150)//300) for x in D]
        i=D.index(3603)
    else:
        o=[6*x-3605*((x+300)//600) for x in D]
        i=D.index(3605)
    print('namespace '+tag+'.'+case)
    print('def D : List ℕ :=',D)
    print('def o : List ℤ :=',o)
    print('def m : List ℤ :=',m)
    if case=='join':
        P,Q=boundary(n)
        print('def P : Keys :=',P)
        print('def Q : Keys :=',Q)
    for p,rows in R['tiles']:
        print(f'def rows{p} : List Row := [')
        for j in range(0,len(rows),5):
            print('  '+', '.join(str(tuple(w)) for w in rows[j:j+5])+(',' if j+5<len(rows) else ']'))
        holes=[(i,x) for x in range(p%3)]
        print(f'def T{p} := rows{p}.flatMap (keys D o m)'+(' ++ '+str(holes) if holes else ''))
        print('set_option maxHeartbeats 8000000 in')
        print('set_option maxRecDepth 8192 in')
        if case=='join':
            print(f'theorem band{p} : Band {n} {p} P Q T{p} := by\n  apply of_sort')
        else:
            print(f'theorem fixed : Exact {n} {p} T{p} := by\n  apply single')
        print('  decide +kernel\n')
    if case=='join':
        lower=1 if tag=='nine' else 5
        exc=[5,11] if tag=='nine' else [7,11,17]
        hypotheses=' '.join(f'(h{x} : s ≠ {x})' for x in exc)
        print(f'''def chain (a b : ℕ) := copies 3 T3 a ++ move (3*a) (copies {p} T{p} b)

theorem assembled (a b : ℕ) : Exact {n} (3*a+{p}*b) (chain a b) :=
  fun w => ((band3.copies a).join (band{p}.copies b)).close _ (perMod _ w)

theorem all_lengths (s : ℕ) (lo : {lower} < s) (odd : s%2 = 1)
    {hypotheses} :
    ∃ a : ℕ, 3*a+{p}*(s%3) = s ∧ Exact {n} s (chain a (s%3)) := by
  let a := (s-{p}*(s%3))/3
  have e : 3*a+{p}*(s%3) = s := by
    unfold a
    by_cases rem : s%3 = 1 <;> omega
  refine ⟨a,e,?_⟩
  have h := assembled a (s%3)
  rw [e] at h
  exact h

#print axioms all_lengths''')
    else:print('#print axioms fixed')
    print('end '+tag+'.'+case+'\n')

print(Path('lean/Glue.lean').read_text())
print('namespace Shift')
for tag,variants in [('nine',['join','five','eleven']),('fifteen',['join','five','seven','eleven','seventeen'])]:
    for case in variants:make(tag,case)
print('end Shift')
