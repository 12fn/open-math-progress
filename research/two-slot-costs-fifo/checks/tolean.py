"""Render the JSON data as Lean literals. No proof search or checks here."""
import json
from pathlib import Path
tables=json.loads(Path('certificate.json').read_text())
def render(t,k):
    for row in t:
        if k<3 or k==6:
            entries,a,b=row
            yield '(['+', '.join(f'(({x},{y}),{u},{v})' for x,y,u,v in entries)+f'],{max(a,0)},{max(b,0)})'
        else:
            h=[(0,0)]*9
            for x,y,u,v in row:h[3*x+y]=(u,v)
            yield str(h)
with open('../lean/Data.lean','w') as f:
    print('import Upper\nset_option maxHeartbeats 4000000',file=f)
    for i,(t,args) in enumerate(zip(tables,['low false 2 alt','mid false 2 alt','ray true 2 alt','low 2 alt','tang 2 alt','improve 5 five','improve true 5 five'])):
        typ,check=('Graph','checkL') if i<3 or i==6 else ('Table','checkU')
        print(f'\ndef data{i} : {typ} := [\n  '+',\n  '.join(render(t,i))+']',file=f)
        print(f'theorem verified{i} : {check} data{i} {args} = true := by decide +kernel',file=f)
