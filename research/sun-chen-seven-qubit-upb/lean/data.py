"""Emit Lean literals only. This does no certificate validation."""
from pathlib import Path
import json
pos,neg=(json.loads(Path(filename).read_text()) for filename in
         ('certificate.json','obstruction.json'))
def axes(d):
    return '[\n  '+',\n  '.join('['+', '.join('('+k+', '+str(x)+', '+str(y)+')' for k,(x,y) in a.items())+']' for a in d['axes'])+']'
print('''import Mathlib.Data.List.Basic
namespace UPB
abbrev Axes := List (List (ℕ × Int × Int))
def good : Axes :=''',axes(pos))
print('def bad : Axes :=',axes(neg))
print('def cases4 : List (List ℕ × List Int) := [')
print(',\n'.join('  ('+str(list(map(int,s)))+', '+str(w)+')' for s,w in pos['weights'].items())+']')
print('end UPB')
directions=json.loads(Path('direction.json').read_text())
print('namespace UPB\ndef anchors : List (List ℕ × Nat) := [')
print(',\n'.join('  ('+str(list(map(int,s)))+', '+str(i-1)+')' for s,(i,v) in directions.items())+']')
print('end UPB')
