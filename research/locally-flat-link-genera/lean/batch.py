# Emit literal Lean statements from the public certificates
import json,math,itertools
from pathlib import Path
C=json.load(open('certificates.json'))
folder=Path('lean/batches');folder.mkdir(exist_ok=True)
for idx,(name,c) in enumerate(C.items()):
 n=name.replace('{','_').replace('}','').replace(',','')
 r=name.count(',')+2
 h=c['cyclic'];V=c['V'];B=c['basis'];t,*p=c['lower']
 claim=f'certify {V} {B} {r} {h} && '
 if t=='arf':claim+=f'(gauss {V} < 0)'
 if t in ['sharp','sig']:claim+=f'sharp {V} {r} {h}'
 if t in ['minor','cyclic']:claim+=f'minorTest {V} {p[0]} {p[1]} {str(t=="minor").lower()}'
 if t=='double':claim+=f'two {V} '+('3 5' if len(V)==6 else '5 7')
 if t=='singular':claim+=f'(det (sym {V}) == 0 && (List.range {len(V)}).any (fun i => (det (minor (sym {V}) i)).natAbs % 3 == 2))'
 k=idx//8
 with open(folder/f'B{k:02}.lean','a' if idx%8 else 'w') as f:
  if idx%8==0:f.write('import Extra\nopen Annuli\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 8000\n')
  f.write(f'theorem checked_{n} : ({claim}) = true := by decide +kernel\n#print axioms checked_{n}\n')
