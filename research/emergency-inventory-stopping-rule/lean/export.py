"""Translate data to closed Lean terms. The proofs never trust this translation."""
import json
from pathlib import Path
import sys
rows=json.loads(Path('certificate.json').read_text())
def ident(r):
    return 'b%d_%d'%(r['S'],r['s'])
print('''import Inventory
namespace Inventory
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096''')
for r in rows:
    name=ident(r)
    print(f'def {name} : Bias := ⟨', ','.join(str(r[k]) for k in ['s','S','g','d','off','on']), '⟩')
    print(f'theorem {name}_checked : testRows {name} = true := by decide +kernel')
from fractions import Fraction
with open(sys.argv[1],'w') as out:
    def emit(*args):
        print(*args,file=out)
    emit('''import Data
import Flow
namespace Inventory
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096''')
    for r in rows:
        if r['s']: continue
        S=r['S']
        v=Fraction(r['g'],r['d'])
        states=[f'(false,{i})' for i in range(14)]+[f'(true,{i})' for i in range(1,14)]
        entries=', '.join(f'({x},{a})' for x,a in zip(states,r['weights']))
        emit(f'''def p{S} : Policy := ⟨0,{S},7,13⟩
def w{S} : Mass := [{entries}]
def v{S} := ratio {v.numerator} {v.denominator}
theorem feas{S} : Feasible {S} v{S} := by
  apply attain (p:=p{S}) (w:=w{S})
  · unfold legal p{S}; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel''')
        if S>6: continue
        emit(f'''theorem best{S} : Best {S} v{S} := by
  refine ⟨feas{S}, ?_⟩
  rintro c ⟨p,w,hp,hS,hw,rfl⟩
  have hs : p.s < {S} := hS ▸ hp.1''')
        emit('  have hcases : '+' ∨ '.join(f'p.s = {s}' for s in range(S))+' := by omega')
        if S==1: emit('  have he := hcases')
        else: emit('  rcases hcases with '+' | '.join(['he']*S))
        for s in range(S):
            b=f'b{S}_{s}'
            emit(f'''  · have hb := lower {b}_checked (by decide +kernel) (by decide +kernel)
      hp hw he hS
    apply le_trans _ hb
    rw [v{S},ratio_le (by decide +kernel) (by decide +kernel)]
    decide +kernel''')
    for i,j in [(2,1),(3,2),(4,3),(5,4),(5,6),(11,5)]:
        emit(f'''theorem lt{i}_{j} : v{i} < v{j} := by
  apply ratio_lt <;> decide +kernel''')
