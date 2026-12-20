"""Optional regression tests for the finite verifiers after a successful build.
Use OBJ=rebuild, source env.sh, then run python3 -B test_checks.py.
The kernel reduces both the positive checks and the rejection results.
"""
from pathlib import Path
import subprocess

def arguments(file, name, lemma):
    decl, = (line for line in Path(file+'.lean').read_text().splitlines()
             if line.startswith('theorem '+name+' :'))
    return decl.split(' := '+lemma+' ')[1].split(' (by decide +kernel)')[0].split()

src = ['''import BankData0
import TileData0
open Cup Cup.Rows
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000''']
def expect(term, outcome):
    src.append(f'example : ({term}) = {str(outcome).lower()} := by decide +kernel')

# Use the argument lists in actual proof terms. Modify a single field at a time.
m,l,c,x,y,d=arguments('BankData0','z7_1_18','Fast.fastZ_sound')
for goal,before,after,moves,ok in [
    (c,x,y,d,True),
    ('19',x,y,d,False),
    (c,'0',y,d,False),
    (c,x,'0',d,False),
    (c,x,y,'[]',False),
    (c,x,y,f'(1 :: {d})',False)]:
    expect(f'Fast.fastZ {m} {l} {goal} {before} {after} {moves}',ok)
a,b,ms,leaves,parents=arguments('TileData0','plate4_0_2','plate')
for left,right,ok in [
    (leaves,parents,True),
    ('[59,61,60,60]',parents,False),
    ('[60,60,60]','[60]',False)]:
    expect(f'inspect {a} {b} {ms} {left} {right}',ok)

# A bin starting at 10 receives one 40-cup packet. Batch layout is in Allocation.lean.
batch=10 + (1<<8) + (1<<40) + ((40+256)<<48)
for w,n,r,code,ok in [
    (50,1,10,batch,True),
    (49,1,10,batch,False),
    (50,2,10,batch,False),
    (50,1,11,batch,False),
    (50,1,10,batch+(1<<8),False)]:
    expect(f'check {w} (tag {n} 40) (tag 1 {r}) [{hex(code)}]',ok)
expect('same (tag B 1) (tag B 1)',False)
subprocess.run(['lean','-j1','--stdin'],input='\n'.join(src)+'\n',text=True,check=True)
print('Kernel regression tests passed for 3 valid checks and 12 rejections.')
