"""Turn the untrusted split hints and positive XML into Lean literals.
The generated proofs use only the public interface of the fixed checker.
"""
from itertools import combinations, product
from pathlib import Path
from xml.etree import ElementTree as ET

pairs = list(combinations(range(8),2))
labels = 'ABCDEFGHIJKLMNOPQRSTUVWXYZab'
pieces = {tag: [] for tag in product((0,1),repeat=4)}

def translate(key, word):
    stream = iter(word)
    home = [{s for s in range(14) if m >> s & 1} for m in key]
    left = 15
    for h in home:
        row = [t in h for t in range(14)]
        left -= sum(x==y for x,y in zip(row,row[1:]))
        left -= sum(x==y==z for x,y,z in zip(row,row[1:],row[2:]))
    def read(w, used):
        i,j = pairs[labels.index(next(stream))]
        f = home[i] - home[j] - used[i] - used[j]
        g = home[j] - home[i] - used[i] - used[j]
        children = []
        for d,s,t in sorted((max(0,4-abs(s-t)),s,t) for s in f for t in g):
            if d <= w:
                more = used.copy()
                more[i] = used[i] | {s,t}
                more[j] = used[j] | {s,t}
                child = read(w-d,more)
                children.append(f'if x == ({s},{t}) then {child} else ')
        param = 'x' if children else '_'
        return f'(.node ({i},{j}) (fun {param} => '+''.join(children)+'.stop))'
    expr = read(left,[set()]*8)
    if next(stream,None) is not None:
        raise ValueError('unused hint')
    return expr

for line in Path('certs/lower.txt').read_text().splitlines():
    *ms,w = line.split()
    r = list(map(int,ms))
    tag = tuple((r[i]>>s)&1 for i,s in ((0,8),(2,0),(5,3),(6,6)))
    value = sum(m << (14*(7-i)) for i,m in enumerate(r))
    pieces[tag].append((value,translate(r,w)))

def output(name, data):
    Path('lean',name+'.lean').write_text(data)

def lookup(entries):
    if not entries:
        return 'fallback r'
    i = len(entries)//2
    k,hint = entries[i]
    return f'if n == {k} then {hint}\n else if n < {k} then ({lookup(entries[:i])})\n else ({lookup(entries[i+1:])})'

final = ''
cases = ''
for tag, entries in pieces.items():
    num = ''.join(map(str,tag))
    args = ' '.join('true' if b else 'false' for b in tag)
    name = 'Case'+num
    output(name,f'''import Sound
namespace B8
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def hints{num} (r : Rows) : Cut :=
 let n := key r
 {lookup(sorted(entries))}

theorem done{num} : ∃ book, launch {args} book = true :=
  ⟨hints{num}, by decide +kernel⟩
end B8
''')
    final += f'import {name}\n'
    cases += f'  · exact done{num}\n'

sol=ET.parse('certs/B8K2P30_Sol10.xml')
fixtures = {(int(m.get('home')),int(m.get('away'))):int(m.get('slot'))
            for m in sol.iter('ScheduledMatch')}
masks=[sum(1<<s for (a,b),s in fixtures.items() if a==i) for i in range(8)]
cal=''.join(f'  | ({i},{j}) => ({fixtures[i,j]},{fixtures[j,i]})\n' for i,j in pairs)
output('Upper',f'''import Model
namespace B8

def witness : Rows := ⟨{','.join(map(str,masks))}⟩
def games : Calendar
{cal}  | _ => (0,0)

theorem upper : valid witness games ∧ score witness games = 10 := by
  unfold valid patterns rowOK
  decide +kernel

#print axioms B8.upper
end B8
''')
output('Result', final + '''import Upper
namespace B8

theorem complete (i j k l : Bool) : ∃ book, launch i j k l book = true := by
  cases i <;> cases j <;> cases k <;> cases l
''' + cases + '''
theorem optimum :
    (∃ r g, valid r g ∧ score r g = 10) ∧
    (∀ r g, valid r g → 10 ≤ score r g) :=
  ⟨⟨witness, games, upper⟩, lower complete⟩

#print axioms B8.optimum
end B8
''')
