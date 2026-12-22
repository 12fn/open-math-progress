from pathlib import Path
for tag in ('P12','P13','D5'):
    q=int(tag[1:])
    mixed=tag.startswith('P')
    n,M,l=(2*q-3,2*q+1,1) if mixed else (5*q-1,5*q,4)
    rows=[list(map(int,x.split())) for x in Path(f'cert/{tag}.txt').read_text().splitlines()]
    Path(f'lean/{tag}.lean').write_text(f'''import Cert
open ESW
set_option maxHeartbeats 0
set_option maxRecDepth 20000
def words{tag} : List Word := {rows}
theorem checked{tag} : check {q} {n} {M} {l} {str(mixed).lower()} words{tag} = true := by decide +kernel
#print axioms checked{tag}
''')
with open('lean/D5.lean','a') as f:
    f.write('theorem simpleFive : simple 5 24 wordsD5 = true := by decide +kernel\n#print axioms simpleFive\n')
