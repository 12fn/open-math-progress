"""Reproduce the signed-to-ordinary step for the smaller seeds.
Run from the package root with numpy, networkx and sympy installed.
No certificates are written."""
import split
from pathlib import Path
words = {
'odd49':'2111112112122212111211122021001121001011111121112212211',
'odd51':'2111112112122212111211122021001121001122111221112212211',
'odd59':'1112111221212210211211211122122021111122222110111022212',
'girth/odd61':'1211112121112200211201211112102020111122222110111022212'}
for name,w in words.items():
    result=[]
    split.save=lambda H,_:result.append(H)
    split.split(11,w)
    H,=result
    p=Path('cert')/(name+'.edges')
    assert sorted(tuple(sorted(e)) for e in H.edges)==sorted(tuple(sorted(map(int,line.split()))) for line in p.read_text().splitlines())
    print('match',name)
