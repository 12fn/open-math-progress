"""Transcribe numerical witnesses, then instantiate the two bounds."""
from pathlib import Path
cases = [(v,6,9,8) for v in range(173,180)] + [(v,7,6,11) for v in range(163,168)]
with open('lean/Witnesses.lean','w') as f, open('lean/Result.lean','w') as t:
    print('import Lower\nnamespace OOC\nset_option maxRecDepth 8192\nset_option maxHeartbeats 8000000',file=f)
    print('import Witnesses\nimport Upper\nimport Dag6\nimport Dag7\nnamespace OOC',file=t)
    for v,k,s,m in cases:
        words=[list(map(int,line.split())) for line in Path(f'cert/{v}.txt').read_text().splitlines()]
        print(f'''
def W{v} : List Raw := {words}
theorem check{v} : verify {v} {k} W{v} = true := by decide +kernel
theorem lower{v} : ∃ C : Code {v}, Ooc {k} C ∧ C.card = {s} :=
  ⟨family {v} W{v}, verify_sound (by decide) check{v}⟩''',file=f)
        print(f'''
theorem exact{v} : Maximum {v} {k} {s} :=
  ⟨lower{v},upperBound (m := {m}) upper{k} (by decide) (by decide) (by decide) (by decide)⟩''',file=t)
    print('end OOC',file=f)
    print('\ntheorem twelve :\n    ' + ' ∧\n    '.join(f'Maximum {v} {k} {s}' for v,k,s,m in cases) +
          ' :=\n  ⟨' + ', '.join(f'exact{v}' for v,k,s,m in cases) + '⟩\n\n#print axioms twelve\nend OOC',file=t)
