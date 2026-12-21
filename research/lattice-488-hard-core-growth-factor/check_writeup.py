"""Check the transcription of the certificates into the reports and Lean claims."""
from pathlib import Path
import re

def require(ok,what):
    if not ok:
        raise ValueError(what)

def lines(name):
    return Path(name).read_text()

a,b,c,l,u = lines('cert/bounds.txt').split()
result,proof = lines('README.md'),lines('proof.md')
for num in (l,u):
    x = num[0]+'.'+num[1:]
    require(x in result and x in proof,'decimal')
require(f'|22|5474461953031890405055583220621575566|{a}|' in proof,'strip 22')
require(f'|24|{b}|{c}|' in proof,'strip 24')
for k,x in zip('ABCLU',(a,b,c,l,u)):
    require(f'def {k} : ℕ := {x}\n' in lines('lean/Strip.lean'),'Lean constants')
def tab(fn):
    return {(m,n):t for n,row in enumerate(lines(fn).splitlines(),1)
            for m,t in enumerate(row.split(),1)}
old,new=tab('printed.txt'),tab('cert/free.txt')
written={}
for line in result.splitlines():
    if line.startswith('| ('):
        _,pairs,before,after,_=line.split('|')
        for m,n in re.findall(r'\((\d+),(\d+)\)',pairs):
            key=int(m),int(n)
            require(key not in written,'repeated coordinate')
            written[key]=before.strip(),after.strip()
require(written=={k:(v,new[k]) for k,v in old.items() if v!=new[k]},'corrections')
for n in range(1,10):
    chunk=lines('lean/Counts.lean').split(f'theorem column{n} : ')[1].split(':= by')[0]
    require(chunk.startswith(f'(List.range 9).map (fun k => f (k+1) {n}) ='),'indices')
    require(re.findall(r'\d+',chunk.split('[')[-1])==[new[m,n] for m in range(1,10)],
            'Lean table')
for p in Path('.').rglob('*'):
    if p.is_file():
        require(p.stat().st_size<5000000,str(p))
print('OK report endpoints, corrections, Lean data, file sizes')
