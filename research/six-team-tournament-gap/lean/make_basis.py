"""Optional regeneration of the integer data in Basis.lean."""
import runpy
from fractions import Fraction as F
from pathlib import Path
s=runpy.run_path('sharp.py')
lines=s['matches'][0].split()
ns=list(map(int,lines[3::2]))
ys=list(map(int,lines[4::2]))
rows=[]
for k in ns:
    if k>=75:
        rows.append(s['library'][k-75])
    else:
        e,v=divmod(k-15,4)
        i,j=s['edges'][e]
        h=sorted(set(range(6))-{i,j})[v]
        rows.append([int(h in a and (i in a or j in a))-int(a==(i,j)) for a in s['edges']])
aug=[list(map(F,r))+[F(i==j) for j in range(15)] for i,r in enumerate(rows)]
for i in range(15):
    j=next(j for j in range(i,15) if aug[j][i])
    aug[i],aug[j]=aug[j],aug[i]
    aug[i]=[x/aug[i][i] for x in aug[i]]
    for j in range(15):
        if i!=j:
            aug[j]=[x-aug[j][i]*y for x,y in zip(aug[j],aug[i])]
inv=[[int(620544*x) for x in r[15:]] for r in aug]
def arr(a):
    return '['+',\n   '.join(map(str,a))+']'
p=Path('lean/Basis.lean')  # run from a folder holding packing.txt, sharp.py and lean/
head,tail=p.read_text().split('-- data\n')
tail=tail.split('-- end data\n')[-1]
p.write_text(head+'-- data\n'+f'''def A : List (List Int) :=
  {arr(rows)}
def B : List (List Int) :=
  {arr(inv)}
def y : List Int := {ys}
def b : List Int := {[int(k>=75) for k in ns]}
'''+'-- end data\n'+tail)
