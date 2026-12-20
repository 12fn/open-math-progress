"""Audit the build and generated table coverage without importing the search code."""
from pathlib import Path

import re

seen=set()
def visit(name):
    if name in seen:
        return
    seen.add(name)
    text=Path(name+'.lean').read_text()
    for imp in re.findall(r'^import (\w+)$',text,re.MULTILINE):
        visit(imp)
visit('Main')
assert seen == {p.stem for p in Path('.').glob('*.lean')}
texts={name:Path(name+'.lean').read_text() for name in sorted(seen)}
def count_all(expr):
    return sum(len(re.findall(expr,text,re.MULTILINE)) for text in texts.values())
print('Local Lean modules reachable from Main', len(seen))
print('Occurrences of decide +kernel',count_all(r'decide \+kernel'))
print('Local lemma or theorem lines',count_all(r'^(?:lemma|theorem) '))
for key in ['rowB','rowS','rowX','lowB','lowS','lowX','plate','small']:
    print(key,count_all(r'^theorem '+key+r'[0-9]'))
for key,lo,hi in [('depth',0,101),('lowCol',102,725),('col',725,2701),('lowFlat',190,746),('flat',746,3621)]:
    cols=[int(v) for text in texts.values() for v in re.findall(r'^theorem '+key+r'(\d+) :',text,re.MULTILINE)]
    assert sorted(cols) == list(range(lo,hi))
    print(key,lo,'through',hi-1)
