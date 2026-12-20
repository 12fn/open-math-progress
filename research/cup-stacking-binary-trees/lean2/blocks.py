import sys,json
sys.path.insert(0,'../lean/gen')
from common import moves
data=json.load(open('../grind3/blocks.json'))
for i,(mv,rows) in enumerate(zip(data,[[(15,0)],[(15,1)],[(6,0),(9,1)],[(7,0),(8,1)]])):
 term=' + '.join(f'single ({x},{j}) 1' for x,j in rows)
 al=','.join(f'(({x},{j}),1)' for x,j in rows)
 print(f'''lemma block{i} : St 3 3 ({term}) := by
  simpa only [toPop_cons,toPop_nil,add_zero] using
    block_ok {moves(mv)} [{al}] (by decide +kernel)
''')
