"""Render witnesses as literal Lean data. No tests or derived entries here."""
from pathlib import Path
import json
data=json.loads((Path(__file__).parent/'certificates/chains.json').read_text())
print('''import Finite
namespace Four
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000''')
for name,w in data.items():
    m,p,q=w['value']
    D=w['D']
    print(f'\nnamespace {name}')
    print('def edges : List Edge :=', [tuple(e) for e in w['edges']])
    print('def B : Table := [\n  '+',\n  '.join(map(str,w['B']))+'\n]')
    print(f'''theorem match_check : checkMatches edges {m} = true := by decide +kernel
theorem inverse_check : checkInverse edges {m} {D} B = true := by decide +kernel
theorem sum_check : valueOK B {D} {m} {p} {q} = true := by decide +kernel
#print axioms match_check
#print axioms inverse_check
#print axioms sum_check
end {name}''')
print('''
theorem comparison : 39115379 < 39225971 ∧ 39225971*8 < 7547*43035 := by decide +kernel
#print axioms comparison
end Four''')
