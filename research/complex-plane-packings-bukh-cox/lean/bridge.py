"""Generate elementary Lean proofs from the real quadratic system to the block model."""
from generate import F,vec
from itertools import combinations_with_replacement

with open("Bridge.lean","w") as out:
 def p(*s): print(*s,file=out)
 p("""import Complete
import Existence
namespace Plane
open Complex Lift
open scoped ComplexConjugate
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def readZ (x : Lift.I → ℝ) : Fin 4 → V5 :=""")
 p('  '+vec(vec(f'⟨x {k},x {k+1}⟩' for k in range(i,i+20,2)) for i in range(2,82,20)))
 for j in range(4):
    for k in range(10):
        index=2+20*j+2*k
        p(f"@[local simp] theorem coord{j}{k} (x : Lift.I → ℝ) : readZ x {j} {k} = ⟨x {index},x {index+1}⟩ := rfl")
 p("""variable (x : Lift.I → ℝ) (hx : x 0 = 1)
    (H : ∀ j, bil x x (system j) = 0)
include hx H

theorem sqrtRow : x 1 ^ 2 = 3 := by
  have e : bil x x [(1,1,1),(-3,0,0)] = 0 := H 0
  norm_num [bil,hx] at e
  nlinarith

""")
 no=1
 def row():
    global no
    p(f'  have e : bil x x {F[no]} = 0 := H {no}')
    p(f'  norm_num [bil,hx] at e')
    no+=1
 for a,n in enumerate([3,4,3]):
    for j,k in combinations_with_replacement(range(n),2):
        p(f'theorem g{a}{j}{k} : B{a} (readZ x {j}) (readZ x {k}) = h {a} (x 1) {j} {k} := by')
        p('  apply Complex.ext')
        p('  ·')
        row()
        p(f'  simp +decide [h,c,t,B{a},Matrix.cons_val,Complex.mul_re,Complex.conj_re,Complex.conj_im]')
        p('  linear_combination e/6')
        p('  ·')
        if j!=k: row()
        p(f'  simp +decide [h,c,t,B{a},Matrix.cons_val,Complex.mul_im,Complex.conj_re,Complex.conj_im]')
        p('  ring' if j==k else '  linear_combination e')
    if a!=1:
        for k in ([0,8,9] if a==0 else [3,6,7]):
            p(f'theorem dep{a}{k} : readZ x 1 {k} + readZ x 2 {k} + readZ x 3 {k} = '+(f'x 1 * readZ x 0 {k}' if a==0 else '0')+' := by')
            p('  apply Complex.ext')
            for _ in range(2):
                p('  ·')
                row()
                p('  simp [Complex.mul_re,Complex.mul_im]')
                p('  linear_combination e')
 for j in range(4):
    p(f'theorem simple{j} (hp : x {2+20*j} ≠ 0) : simple5 (readZ x {j}) := by')
    p('  refine ⟨fun h => hp (congrArg Complex.re h), ?_, ?_, ?_⟩')
    for k in range(3):
        p('  · apply Complex.ext')
        for _ in range(2):
            p('    ·')
            row()
            p('  simp [Complex.mul_re,Complex.mul_im]')
            p('  linear_combination e')
assert no==71
# Indent proof blocks
s=''
for line in open('Bridge.lean'):
    if not line.startswith(' ') or line.startswith('  · apply'): indent=''
    if line.strip()=='·':
        indent=line[:-2]
        s+=line
    else: s+=indent+line
open('Bridge.lean','w').write(s+'end Plane\n')
