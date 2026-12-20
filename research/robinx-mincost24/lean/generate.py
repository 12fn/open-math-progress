"""Transcribe XML by DOM, independently of both search and the main verifier."""
from pathlib import Path
from xml.dom.minidom import parse
import sys
import hashlib

def xml(path):
    return parse(str(path)).getElementsByTagName

def fields(x, names):
    return tuple(int(x.getAttribute(k)) for k in names.split())

def prices():
    data=Path('sources/MinCost24.xml')
    if hashlib.sha256(data.read_bytes()).hexdigest()!='b9b3f5f32fb46b1e518af69ef9ab36affd49e9d3e2cb310723ce2ec2761e2c4c':
        raise ValueError('instance digest')
    rows=sorted(fields(c,'slot team1 team2 cost') for c in xml(data)('cost'))
    out='import Model\n\n'
    if len(rows)!=13248:
        raise ValueError('count')
    p=0
    for r in range(23):
        out+=f'def round{r} : List (List Nat) := [\n'
        groups=[]
        for i in range(24):
            block=[]
            for j in range(24):
                s,h,a,c=rows[p]
                if (s,h,a)!=(r,i,j) or c<0:
                    raise ValueError('table')
                block.append(c)
                p+=1
            groups.append('  '+str(block))
        out+=',\n'.join(groups)+']\n\n'
    out+='def minCost24 : Prices := ['+', '.join(f'round{r}' for r in range(23))+']\n'
    return out

def witness(path,name):
    doc=xml(path)
    games=[fields(c,'home away slot') for c in doc('ScheduledMatch')]
    return f'def {name} : Schedule := [\n'+',\n'.join(f'  ⟨{h}, {a}, {r}⟩' for h,a,r in games)+']\n'

def solution(path):
    return 'import Model\n\n'+witness('sources/incumbent.xml','reference')+'\n'+witness(path,'candidate')

if __name__=='__main__':
    for name,content in [('Prices',prices()),('Fixtures',solution('certificates/MinCost24.xml'))]:
        path=Path('lean')/(name+'.lean')
        if '--verify' in sys.argv:
            if path.read_text()!=content:
                raise ValueError(f'transcription mismatch in {path}')
        else:
            path.write_text(content)
