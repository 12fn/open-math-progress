"""Translate the numeric certificate to explicit Lean proof terms. Run from lean/."""
import re
import sys

instance=sys.argv[1] if len(sys.argv)>1 else "diameter"
row={"diameter":66, "second":64}[instance]
from pathlib import Path
from ast import literal_eval

def explain(src,dst):
    for turn,(a,b) in enumerate((src,src[::-1])):
        if type(a) is not tuple:
            continue
        x,y=a
        if dst==(x,(y,b)):
            return ('flip twist' if turn else 'twist')
        if dst==(y,(x,b)):
            return ('flip cross' if turn else 'cross')
        if b==dst[1] and type(dst[0]) is tuple:
            sub=explain(a,dst[0])
            if sub:
                return ('other' if turn else 'inside')+' ('+sub+')'

def lean(t):
    if type(t) is int:
        return f'(tip {t})'
    return '(fork '+lean(t[0])+' '+lean(t[1])+')'

rows=list(map(literal_eval,Path(f'../cert/{instance}.path').read_text().splitlines()))
n=len(rows)-1
print('''import NNI

namespace NNI.Witness'''+str(row)+'''
open Tree
''')
for i,t in enumerate(rows):
    print(f'def t{i} : Tree := {lean(t)}')
print()
for i,(s,t) in enumerate(zip(rows,rows[1:])):
    term=explain(s,t)
    assert term
    print(f'theorem step{i} : Walk t{i} t{i+1} 1 := {term}')
print()
print('theorem upper : Walk t0 t%d %d :='%(n,n))
print('  '+''.join('step%d.append ('%j for j in range(n-1))+'step%d'%(n-1)+')'*(n-1))
print('''
theorem labelled : leaves t0 = [1,2,3,4,5,6,7,8,9,10,11,12] := by
  decide +kernel

theorem sameLeaves : (leaves t0).Perm (leaves t%d) := conserved upper
'''%n)
letters=re.findall('[a-z]',Path(f'../cert/{row}.txt').read_text().split()[0])
print('def colour : Nat → Nat')
for i,c in enumerate(letters):
    print(f'  | {i+1} => {ord(c)-96}')
print('  | _ => 0')
print(f'''
theorem safe : Safe colour t0 := by
  unfold t0
  repeat' first | rfl | apply Safe.cherry | apply Safe.single | apply Safe.join
  all_goals
    intro i h
    simp [colour] at h
    split at h <;> simp_all

theorem projection (k) :
    Walk (paint colour t0) (paint colour t{n}) k ↔ Walk t0 t{n} k := by
  apply safe.exact
  apply sameLeaves.nodup_iff.mp
  rw [labelled]
  decide +kernel

#print axioms projection

-- The potential and its three properties are supplied as hypotheses.
theorem exact_if (f : Tree → Nat) (lip : Potential f)
    (hs : f (paint colour t0) = 0) (ht : f (paint colour t{n}) = {n}) :
    Walk t0 t{n} {n} ∧ ∀ k, Walk t0 t{n} k → {n} ≤ k := by
  refine ⟨upper, ?_⟩
  intro k p
  have h := bound lip (p.map colour)
  simpa [hs, ht] using h

#print axioms upper
#print axioms labelled
#print axioms sameLeaves
#print axioms exact_if
end NNI.Witness{row}''')
