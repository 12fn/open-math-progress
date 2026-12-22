"""Print Cases.lean with the finite data taken from ../certificates/certificate.json.
The general definitions before the first case are copied from the existing Cases.lean."""
import json
from pathlib import Path

here=Path(__file__).resolve().parent
def seq(it):return '['+', '.join(it)+']'
out=(here/'Cases.lean').read_text().split('def s1 :')[0]
data=json.loads((here.parent/'certificates'/'certificate.json').read_text())
for i,(F,B,t,L,records,_) in enumerate(data[1],1):
    arrays=[f"face {j} {F[j]}" for j in sorted(range(3),key=lambda j:len(F[j]))]
    codes=seq(f'⟨{a},{k},{v}⟩' for a,k,v in records)
    out+=f'def s{i} : CaseData := ⟨\n  '+',\n  '.join(arrays)+f',\n  {B}, {3 if any(t) else 1}, {t}, {L},\n  {codes}⟩\n'
    out+=f'theorem id{i} : identities s{i} && bounds s{i} := by decide +kernel\n'
    out+=f'theorem det{i} : det (matrix s{i}) ≠ 0 := by decide +kernel\n#print axioms id{i}\n#print axioms det{i}\n\n'
print(out+'end Arithmetic')
