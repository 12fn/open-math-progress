"""Translate the binary certificate into small independent kernel computations.
Run under lean/. Only theorem statements and applications of the public rules
are generated. No trusted link between the file and these numerals is needed.
"""
from pathlib import Path
import sys
raw = Path('../cert/four.bin').read_bytes()
words = memoryview(raw).cast('I')
assert sys.byteorder == 'little'
out = Path('Generated')
out.mkdir(exist_ok=True)
blocks, joins = [], []
def length(i):
    return 1 if words[i]%16 else words[i]//16
def cover(p, i):
    assert not words[i]%16 and len(p)<7
    j = i+1
    children = []
    for x in reversed(range(p[0] if p else 81)):
        children.append(j)
        j += length(j)
    assert j == i+length(i)
    children.reverse()
    def part(lo,n):
        start = children[lo+n-1]
        stop = children[lo]+length(children[lo])
        if stop-start <= 1560:
            w = raw[4*start:4*stop][::-1].hex().lstrip('0') or '0'
            name = f'B{start}'
            blocks.append((stop-start,
                f'theorem {name} : Region r.closed {p} {lo} {n} :=\n'
                f'  r.checked {p} {lo} {n} 0x{w} (by decide +kernel)\n'))
            return f'({name} r)'
        if n == 1:
            sub = cover([lo]+p, start)
            return f'(r.single {p} {lo} {sub})'
        h = n//2
        return f'(r.join {p} {lo} {h} {n-h}\n  {part(lo,h)}\n  {part(lo+h,n-h)})'
    term = part(0,len(children))
    name = f'N{i}'
    joins.append(f'theorem {name} (r : Rules) : r.closed {p} :=\n  r.branch {p} (by decide) {term}\n')
    return f'({name} r)'
cover([],0)
assert length(0) == len(words)
preamble = '''open MM
set_option maxHeartbeats 0
set_option maxRecDepth 100000
'''
# Spread larger blocks over modules to reduce scheduling variation.
modules = [[] for _ in range(72)]
for i,(_,t) in enumerate(sorted(blocks,reverse=True)):
    modules[i%len(modules)].append(t)
imports = ''
for i,group in enumerate(modules):
    module = f'Part{i:02}'
    imports += f'import Generated.{module}\n'
    (out/(module+'.lean')).write_text('import Verify\n'+preamble+'variable (r : Rules)\n'+'\n'.join(group))
(out/'All.lean').write_text(imports + preamble + '\n'.join(joins))
print(len(blocks),'batches,',len(joins),'joins')
