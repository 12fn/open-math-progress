"""Check the Lean result, match its list to the JSON, and attack a closed proof."""
from pathlib import Path
import re,subprocess,json
root=Path(__file__).resolve().parent
source=(root/'Main.lean').read_text()
block=source.split('def rows : List V := [')[1].split(']')[0]
rows=[list(map(int,m.split(','))) for m in re.findall('⟨([0-9,]+)⟩',block)]
if rows!=json.loads((root.parent/'certificate.json').read_text()):
    raise ValueError('row list mismatch')
def run(args,stdin=None):
    p=subprocess.run(['bash','run.sh',*args],cwd=root,input=stdin,text=True,
                     stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    return p.returncode,p.stdout
status,out=run([])
print(out,end='')
if status or out.strip()!="'Voting.result' depends on axioms: [propext, Classical.choice, Quot.sound]":
    raise ValueError('Lean verification failed')
# In-memory mutation of a certificate row, retaining its total.
bad=source.replace('⟨92,160,312,321,407,323,76,68⟩','⟨92,161,315,320,404,323,76,68⟩',1)
status,out=run(['--stdin'],bad)
if status==0 or "error:" not in out or 'decide' not in out:
    raise ValueError('unexpected response to mutation: '+out)
print('Lean rejected the sum-preserving row change:',out.splitlines()[0])
