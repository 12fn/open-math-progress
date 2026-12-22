"""Emit the oriented PD computations on the same literal matrices."""
import sys
sys.path.insert(0,'.')
from check import *
C=json.load(open('certificates.json'));R=release()
folder=Path('lean/pds');folder.mkdir(exist_ok=True)
for idx,d in enumerate(workbook()):
 n=d['name']
 s,c=pd(d,R[0][n]);B,F=seifert((s,c),True)
 p=parse(d['pd_notation_vector'])
 nxt={}
 for (a,b,u,v),sign in zip(p,s):
    nxt[a]=u
    if sign==1:nxt[v]=b
    else:nxt[b]=v
 lens=list(map(len,sorted(sorted(cyc) for cyc in cycles(nxt))))
 nm=n.replace('{','_').replace('}','').replace(',','')
 data=' '.join(map(str,[p,s,lens,c,B,F,C[n]['V']]))
 with open(folder/f'P{idx//5:02}.lean','a' if idx%5 else 'w') as f:
    if idx%5==0:f.write('import Diagram\nopen Annuli\nset_option maxHeartbeats 16000000\nset_option maxRecDepth 8000\n')
    f.write(f'theorem PD{nm} : diagram {data} = true := by decide +kernel\n#print axioms PD{nm}\n')
